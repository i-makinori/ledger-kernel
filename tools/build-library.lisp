;;;; build-library.lisp -- make the library's .ledger files from its .proof files
;;;;
;;;; From the repository root, after changing a .proof, .deduction or .system file:
;;;;   sbcl --script tools/build-library.lisp
;;;;
;;;; The record at the head of a .ledger file says "checked on this system": look
;;;; at the difference before committing it.

(require :asdf)
(asdf:load-asd (merge-pathnames "ledger-kernel.asd" (uiop:getcwd)))
(let ((*standard-output* (make-broadcast-stream)))
  (asdf:load-system :ledger-kernel/prover))
(in-package :ledger-kernel)

(loop for (file . commands) in (compile-library)
      for path = (library-file file)
      for text = (ledger-file-text file commands)
      do (unless (and (probe-file path) (string= text (uiop:read-file-string path)))
           (with-open-file (out path :direction :output :if-exists :supersede)
             (write-string text out))
           (format t "made ~A~%" file)))
