;;;; library.lisp -- theories: what they assume and what is proved in them

(in-package :ledger-kernel)

;;; The kernel has no logic of its own. A library (i-makinori/ledger-math-library)
;;; has one directory per theory, theories/ID/, with everything that belongs to
;;; it and a file theory.sexp:
;;;
;;;   (:theory "ZF set theory"            ; its title
;;;    :uses ("logic")                    ; the theories it is built on
;;;    :files ("00-zf.system"             ; its own files, in loading order
;;;            "01-empty-set.ledger"))
;;;
;;; The .system files say what is assumed: its language, axioms, rules and
;;; abbreviations. They are believed as written. The .ledger files say what is
;;; proved, and are checked. So whoever uses a theory has to agree with its
;;; .system files, and those of the theories it uses, and with nothing else.

(defstruct (theory (:constructor make-theory (id title uses files)))
  "USES are ids; FILES absolute pathnames of its own files, in loading order."
  (id nil :read-only t) (title nil :read-only t) (uses nil :read-only t) (files nil :read-only t))

(defun library-directory ()
  "Where the library is: the environment variable LEDGER_LIBRARY, or the
directory ledger-math-library beside this repository."
  (uiop:ensure-directory-pathname
   (or (uiop:getenvp "LEDGER_LIBRARY")
       (asdf:system-relative-pathname :ledger-kernel "../ledger-math-library/"))))

(defun theory-id-p (x)
  (and (stringp x) (plusp (length x))
       (every (lambda (c) (or (alphanumericp c) (find c "-_"))) x)))

(defun theory-file-name-p (x)
  "T iff X names a .system or .ledger file, without a directory."
  (and (stringp x) (notany (lambda (c) (find c "/\\*?[")) x)
       (member (pathname-type x) '("system" "ledger") :test #'equal)
       t))

(defun read-theory (id &optional (library (library-directory)))
  "The theory of LIBRARY's directory theories/ID/."
  (unless (theory-id-p id) (error "~S is not a theory's name." id))
  (let* ((directory (merge-pathnames (format nil "theories/~A/" id) library))
         (path (or (probe-file (merge-pathnames "theory.sexp" directory))
                   (error "There is no theory ~A in ~A (see README: a library of theories is needed)."
                          id library))))
    (check-plain-text path)
    (let ((form (with-open-file (in path :external-format :utf-8)
                  (with-standard-io-syntax
                    (let ((*read-eval* nil) (*package* (find-package :ledger-kernel))) (read in))))))
      (flet ((list-of-p (x test) (and (proper-list-p x) (every test x))))
        (unless (and (proper-list-p form) (= (length form) 6)
                     (equal (list (first form) (third form) (fifth form)) '(:theory :uses :files))
                     (stringp (second form))
                     (list-of-p (fourth form) #'theory-id-p)
                     (list-of-p (sixth form) #'theory-file-name-p))
          (error "~A must be (:theory \"TITLE\" :uses (\"THEORY\"...) :files (\"NAME.system\" or ~
                  \"NAME.ledger\"...))." path)))
      (destructuring-bind (title uses files) (list (second form) (fourth form) (sixth form))
        (make-theory id title uses
                     (mapcar (lambda (name) (merge-pathnames name directory)) files))))))

(defun theory-ids (&optional (library (library-directory)))
  "The ids of the theories of LIBRARY, in alphabetical order."
  (sort (loop for path in (directory (merge-pathnames "theories/*/theory.sexp" library))
              collect (first (last (pathname-directory path))))
        #'string<))

(defun theory-with-uses (id &optional (library (library-directory)))
  "The theory ID and those it is built on, each once, in loading order."
  (labels ((add (id done open)
             (cond ((find id done :key #'theory-id :test #'string=) done)
                   ((member id open :test #'string=)
                    (error "Theories that use each other: ~{~A~^, ~}." (reverse (cons id open))))
                   (t (let ((theory (read-theory id library)))
                        (cons theory
                              (reduce (lambda (done used) (add used done (cons id open)))
                                      (theory-uses theory) :initial-value done)))))))
    (reverse (add id nil nil))))

(defun theory-all-files (id &optional (library (library-directory)))
  "The files of the theory ID and of those it is built on, in loading order."
  (mapcan (lambda (theory) (copy-list (theory-files theory))) (theory-with-uses id library)))

(defun load-file (path &optional ledger)
  "LEDGER (or a new one) extended by the .system or .ledger file PATH."
  (unless (probe-file path)
    (error "There is no file ~A.~:[~; If its library makes it from other files, do that first ~
            (ledger-math-library: sbcl --script tools/build.lisp).~]"
           path (equal (pathname-type path) "ledger")))
  (if (string= (pathname-type path) "system")
      (bootstrap-kernel-from-spec-file path :ledger ledger)
      (read-ledger-from-file path :ledger ledger)))

(defun load-files (paths &optional ledger)
  "LEDGER (or a new one) extended by the files PATHS in order."
  (with-verdict-cache ()
    (reduce (lambda (ledger path) (load-file path ledger)) paths :initial-value ledger)))

(defun load-theory (id &optional (library (library-directory)))
  "The ledger of LIBRARY's theory ID, e.g. \"zf\", every proof re-verified."
  (load-files (theory-all-files id library)))
