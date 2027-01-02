;;;; seal-library.lisp -- write the record (:rests-on ...) of each library
;;;; .ledger file: which axioms and rules it rests on, and their hash
;;;;
;;;; From the repository root, after changing a library file or a system:
;;;;   sbcl --script tools/seal-library.lisp
;;;;
;;;; Every proof is checked first. Sealing says "checked on this system": look
;;;; at the difference before committing it.

(require :asdf)
(asdf:load-asd (merge-pathnames "ledger-kernel.asd" (uiop:getcwd)))
(let ((*standard-output* (make-broadcast-stream)))
  (asdf:load-system :ledger-kernel))
(in-package :ledger-kernel)

(defun without-record (commands)
  (if (eq (car (first commands)) :rests-on) (rest commands) commands))

(defun theory-records (id)
  "Alist of file -> record for the .ledger files of theory ID."
  (let ((ledger nil) (records nil))
    (dolist (file (theory-files id) records)
      (let ((path (library-file file)))
        (if (string= (pathname-type path) "system")
            (setf ledger (load-file path ledger))
            (let ((base (ledger-count ledger)))
              (setf ledger (ledger-from-commands (without-record (read-forms-from-file path))
                                                 :ledger ledger))
              (push (cons file (module-record (nthcdr base (ledger-entries ledger)) ledger))
                    records)))))))

(defun text-without-record (path)
  (let ((text (uiop:read-file-string path :external-format :utf-8)))
    (if (uiop:string-prefix-p "(:rests-on" text)
        (string-left-trim '(#\Newline)
                          (subseq text (nth-value 1 (let ((*read-eval* nil)) (read-from-string text)))))
        text)))

(defun record-text (record)
  (destructuring-bind (op hash groups) record
    (format nil "(~(~S~) ~S~% (~(~{~A~^~%  ~}~)))~%" op hash groups)))

(let ((records nil))
  (dolist (theory *theories*)
    (loop for (file . record) in (theory-records (first theory))
          for known = (assoc file records :test #'string=)
          do (cond ((null known) (push (cons file record) records))
                   ((not (equal (cdr known) record))
                    (error "~A rests on different things in different theories." file)))))
  (loop for (file . record) in (sort records #'string< :key #'car)
        for path = (library-file file)
        for text = (concatenate 'string (record-text record) (text-without-record path))
        do (unless (string= text (uiop:read-file-string path :external-format :utf-8))
             (with-open-file (out path :direction :output :if-exists :supersede
                                       :external-format :utf-8)
               (write-string text out))
             (format t "sealed ~A~%" file))))
