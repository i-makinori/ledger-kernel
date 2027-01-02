;;;; source.lisp -- making .ledger files from the .proof files people write

(in-package :ledger-kernel)

(export '(check-and-extend-by-deduction replay-source compile-theory))

;;; A .proof file has the commands of a .ledger file (persistence.lisp) and
;;; one more, a theorem proved from a hypothesis and stated as an implication:
;;;
;;;   (:th-ded NAME HYPOTHESIS PROOF)
;;;
;;; Here it is carried out as an ordinary proof (deduction.lisp), so that the
;;; .ledger file holds only what the kernel knows: each line justified by an
;;; axiom, a rule or a theorem. The .ledger files are the library; they can
;;; be checked without anything in this directory.
;;;
;;; Every theorem with hypotheses, P |- C, is followed by its implication
;;; NAME/IMP, |- P -> C, where that can be derived. It is then in the file of
;;; the theorem itself, and never in that of whichever theorem needs it first,
;;; which would depend on the files loaded before.

(defun source-path (path)
  "The .proof file from which the .ledger file PATH is made."
  (make-pathname :type "proof" :defaults path))

(defun system-deduction-rules (path rules ledger)
  "RULES with those of the .deduction file beside the .system file PATH, if
there is one. LEDGER has that system."
  (let ((file (probe-file (make-pathname :type "deduction" :defaults path))))
    (if file (add-deduction-clauses rules (read-forms-from-file file) ledger) rules)))

(defun with-implication (name rules ledger)
  "LEDGER with the implication of its theorem NAME, if it has hypotheses and
the implication can be derived."
  (let ((e (first (derived-entries name ledger))))
    (if (and (proof-hypotheses (second (entry-payload e))) (deduction-rules-discharge rules))
        (or (catch 'expand-deduction (nth-value 1 (add-implication e rules ledger)))
            ledger)
        ledger)))

(defun replay-source-command (ledger rules command)
  "LEDGER extended by COMMAND of a .proof file."
  (case (first command)
    (:th (with-implication (second command) rules (replay-command ledger command)))
    (:th-ded (with-implication (second command) rules
               (apply #'check-and-extend-by-deduction ledger rules (rest command))))
    (t (replay-command ledger command))))

(defun replay-source (commands ledger rules)
  "LEDGER extended by the COMMANDS of a .proof file."
  (with-verdict-cache ()
    (reduce (lambda (ledger command) (replay-source-command ledger rules command))
            commands :initial-value ledger)))

(defun ledger-file-commands (module ledger)
  "The commands of the .ledger file that rebuilds the entries MODULE of
LEDGER, its record first."
  (cons (module-record module ledger) (remove nil (mapcar #'entry-command module))))

(defun compile-theory (id)
  "An alist, .ledger file name -> its commands made from the .proof file, for
the theory ID."
  (with-verdict-cache ()
    (let ((ledger nil) (rules (make-deduction-rules)) (files nil))
      (dolist (file (theory-files id) (nreverse files))
        (let ((path (library-file file)) (base (if ledger (ledger-count ledger) 0)))
          (cond ((string= (pathname-type path) "system")
                 (setf ledger (load-file path ledger)
                       rules (system-deduction-rules path rules ledger)))
                (t
                 (setf ledger (replay-source (read-forms-from-file (source-path path)) ledger rules))
                 (push (cons file (ledger-file-commands (nthcdr base (ledger-entries ledger)) ledger))
                       files))))))))

(defun compile-library ()
  "COMPILE-THEORY for every theory. Signals an error if a file of several
theories does not come out the same in all of them."
  (let ((files nil))
    (dolist (theory *theories* (nreverse files))
      (loop for (file . commands) in (compile-theory (first theory))
            for known = (assoc file files :test #'string=)
            do (cond ((null known) (push (cons file commands) files))
                     ((not (equal (rest known) commands))
                      (error "~A comes out differently in different theories." file)))))))

(defun ledger-file-text (file commands)
  "The text of the .ledger FILE with COMMANDS, each proof line on a line."
  (with-standard-io-syntax
    (let ((*package* (find-package :ledger-kernel)) (*print-case* :downcase)
          (*print-readably* nil))
      (with-output-to-string (out)
        (format out ";;; ~A -- made from ~A by tools/build-library.lisp; do not edit~%"
                (file-namestring file) (file-namestring (source-path file)))
        (dolist (command commands)
          (case (first command)
            (:th (destructuring-bind (name proof) (rest command)
                   (format out "(:th ~S~% (~{~S~^~%  ~}))~%" name proof)))
            (:rests-on (destructuring-bind (hash groups) (rest command)
                         (format out "(:rests-on ~S~% (~{~S~^~%  ~}))~%" hash groups)))
            (t (format out "~S~%" command))))))))
