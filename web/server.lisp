;;;; server.lisp -- the HTTP server (Hunchentoot)
;;;;
;;;;   GET  /                          the single-page UI (static/index.html)
;;;;   GET  /static/...                JS / CSS
;;;;   GET  /api/worlds                available worlds
;;;;   GET  /api/entries?world=zf      every entry of a world (summary)
;;;;   GET  /api/entry?world=zf&k=12   one entry, with its proof
;;;;   POST /api/check                 {"world": "zf", "proof": "((0 ...) ...)"}
;;;;
;;;; A server is a LEDGER-ACCEPTOR, which holds all it needs; several can run
;;;; side by side. It binds to 127.0.0.1 by default; put a reverse proxy in
;;;; front of it to serve it publicly (web/deploy/). /api/check reads
;;;; untrusted text with SAFE-READ-FORMS, within a size limit, a time limit
;;;; and a limit on concurrent checks. Nothing is ever added to a ledger.

(in-package :ledger-kernel)

(defconstant +max-request-body-length+ 262144)

(defun web-file (name)
  "The pathname of NAME under web/static/."
  (asdf:system-relative-pathname :ledger-kernel (concatenate 'string "web/static/" name)))

(defclass ledger-acceptor (hunchentoot:acceptor)
  ((worlds :initarg :worlds :reader acceptor-worlds)
   (check-timeout :initarg :check-timeout :reader acceptor-check-timeout)
   ;; Checking is CPU-bound, so only so many run at once.
   (check-slots :initarg :check-slots :reader acceptor-check-slots)
   (static-files :initform (hunchentoot:create-folder-dispatcher-and-handler
                            "/static/" (web-file ""))
                 :reader acceptor-static-files))
  (:default-initargs :document-root nil :access-log-destination nil))

(defmethod hunchentoot:process-connection :around ((acceptor ledger-acceptor) socket)
  (declare (ignore socket))
  (let ((hunchentoot:*hunchentoot-default-external-format*
          (flexi-streams:make-external-format :utf-8))
        (hunchentoot:*default-content-type* "text/html; charset=utf-8"))
    (call-next-method)))

(defmethod hunchentoot:acceptor-dispatch-request ((acceptor ledger-acceptor) request)
  (let ((path (hunchentoot:script-name request))
        (worlds (acceptor-worlds acceptor)))
    (flet ((world () (find-world (or (hunchentoot:get-parameter "world" request) "zf") worlds)))
      (cond
        ((string= path "/")
         (hunchentoot:handle-static-file (web-file "index.html") "text/html; charset=utf-8"))
        ((string= path "/api/worlds") (json-reply (lambda () (api-worlds worlds))))
        ((string= path "/api/entries") (json-reply (lambda () (api-entries (world)))))
        ((string= path "/api/entry")
         (json-reply (lambda ()
                       (api-entry (world)
                                  (or (parse-integer (or (hunchentoot:get-parameter "k" request) "")
                                                     :junk-allowed t)
                                      (error "Missing or invalid parameter k."))))))
        ((string= path "/api/check") (check-reply acceptor request))
        (t (let ((handler (funcall (acceptor-static-files acceptor) request)))
             (if handler (funcall handler) (call-next-method))))))))

(defun json-response (data &optional (status 200))
  (setf (hunchentoot:content-type*) "application/json; charset=utf-8"
        (hunchentoot:return-code*) status)
  (encode-json-string data))

(defun json-error (status fmt &rest args)
  (json-response (json-obj "error" (apply #'format nil fmt args)) status))

(defun json-reply (thunk)
  "Encode (FUNCALL THUNK) as JSON; any error becomes a 400 {\"error\": ...}.
Running out of stack on absurdly nested input is answered too, instead of
taking the thread down."
  (handler-case (json-response (funcall thunk))
    (error (c) (json-error 400 "~A" c))
    (serious-condition (c) (json-error 400 "Request too complex (~A)." (type-of c)))))

(defun check-reply (acceptor request)
  "Answer POST /api/check: 413 if the body is too large, before it is read;
503 at once, rather than queueing, if all check slots are busy."
  (let ((length (parse-integer (or (hunchentoot:header-in :content-length request) "")
                               :junk-allowed t))
        (slots (acceptor-check-slots acceptor)))
    (cond
      ((and length (> length +max-request-body-length+))
       (json-error 413 "The request is too large."))
      ((sb-thread:try-semaphore slots)
       (unwind-protect (json-reply (lambda () (checked-request acceptor request)))
         (sb-thread:signal-semaphore slots)))
      (t (json-error 503 "The checker is busy; please try again in a moment.")))))

(defun checked-request (acceptor request)
  (let ((body (or (hunchentoot:raw-post-data :request request :force-text t) "{}")))
    (when (> (length body) +max-request-body-length+)
      (error "The request is too large."))
    (let ((parameters (yason:parse body)))
      (unless (hash-table-p parameters)
        (error "The request must be a JSON object."))
      (api-check (find-world (or (gethash "world" parameters) "zf") (acceptor-worlds acceptor))
                 (or (gethash "proof" parameters) "")
                 :timeout (acceptor-check-timeout acceptor)))))

(defun start-web-server (&key (port 8080) (address "127.0.0.1")
                           (check-timeout +check-timeout-seconds+)
                           (max-concurrent-checks 2)
                           (max-threads 16)
                           (worlds (load-worlds)))
  "Serve the UI at http://ADDRESS:PORT/ and return the acceptor, for
STOP-WEB-SERVER. CHECK-TIMEOUT (seconds per check), MAX-CONCURRENT-CHECKS
and MAX-THREADS (connections served at once) bound what one client can make
the server do."
  (hunchentoot:start
   (make-instance 'ledger-acceptor
                  :port port :address address :worlds worlds
                  :check-timeout check-timeout
                  :check-slots (sb-thread:make-semaphore :count max-concurrent-checks)
                  :taskmaster (make-instance 'hunchentoot:one-thread-per-connection-taskmaster
                                             :max-thread-count max-threads
                                             :max-accept-count (* 2 max-threads)))))

(defun stop-web-server (acceptor)
  "Stop a server started by START-WEB-SERVER."
  (hunchentoot:stop acceptor))
