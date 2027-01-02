;;;; profile.lisp -- where loading a theory spends its time and memory
;;;;
;;;; From the repository root:
;;;;   sbcl --script tools/profile.lisp                (every theory)
;;;;   THEORY=peano TOP=30 sbcl --script tools/profile.lisp
;;;;
;;;; Needs the library beside this repository, as the README says. Prints the time and allocation of each library file, then the functions
;;;; the time goes to. SBCL only.

(require :asdf)
(require :sb-sprof)
(asdf:load-asd (merge-pathnames "ledger-kernel.asd" (uiop:getcwd)))
(let ((*standard-output* (make-broadcast-stream)))
  (asdf:load-system :ledger-kernel))
(in-package :ledger-kernel)

(defun measure (thunk)
  "(VALUES result seconds megabytes-allocated) of calling THUNK."
  (let* ((bytes (sb-ext:get-bytes-consed))
         (start (get-internal-real-time))
         (result (funcall thunk)))
    (values result
            (/ (- (get-internal-real-time) start) (float internal-time-units-per-second))
            (/ (- (sb-ext:get-bytes-consed) bytes) 1e6))))

(defun report-files (id)
  "Load theory ID file by file, printing what each one costs."
  (format t "~&~%~A~%~44A ~8@A ~10@A~%" id "file" "seconds" "MB")
  (let ((ledger nil) (total-seconds 0) (total-megabytes 0))
    (with-verdict-cache ()
      (dolist (file (theory-all-files id))
        (multiple-value-bind (new seconds megabytes)
            (measure (lambda () (load-file file ledger)))
          (setf ledger new)
          (incf total-seconds seconds)
          (incf total-megabytes megabytes)
          (format t "~44A ~8,2F ~10,1F~%" (file-namestring file) seconds megabytes))))
    (format t "~44A ~8,2F ~10,1F~%" "total" total-seconds total-megabytes)))

(defun report-functions (id top)
  "The TOP functions by time while loading theory ID."
  (sb-sprof:with-profiling (:mode :cpu :max-samples 100000)
    (load-theory id))
  (sb-sprof:report :type :flat :max top))

(let* ((chosen (uiop:getenvp "THEORY"))
       (ids (if chosen (list chosen) (theory-ids)))
       (top (parse-integer (or (uiop:getenvp "TOP") "20"))))
  (dolist (id ids)
    (report-files id)
    (report-functions id top)))
