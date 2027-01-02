;;;; framework.lisp -- minimal self-test framework
;;;; Part of the ledger-kernel/tests system (see ledger-kernel.asd).
;;;;
;;;; The self tests live in the LEDGER-KERNEL package itself (they
;;;; exercise internal, unexported functions), but only in the separate
;;;; LEDGER-KERNEL/TESTS system, so loading the kernel alone never defines
;;;; or runs any of them.
;;;;
;;;; The kernel proper keeps all of its state in explicit arguments; the
;;;; one special variable below belongs to the test harness only and just
;;;; tallies results so that ASDF:TEST-SYSTEM can report failure.

(in-package :ledger-kernel)

(defvar *expect-results* nil
  "While RUN-ALL-SELF-TESTS is running, a cons (PASSED . FAILED) that
EXPECT increments. NIL outside of it, in which case EXPECT only prints.")

(defun expect (label got expected)
  "Print a [pass]/[FAIL] line for LABEL, comparing GOT and EXPECTED as
generalized booleans. Returns T on pass, NIL on failure."
  (let ((ok (eql (not (null got)) (not (null expected)))))
    (when *expect-results*
      (if ok
          (incf (car *expect-results*))
          (incf (cdr *expect-results*))))
    (format t "[~:[FAIL~;pass~]] ~A~%" ok label)
    ok))

(defun call-with-tally (title thunk)
  "Run THUNK, tallying its EXPECTs; print a summary under TITLE and return
T if every check passed (second value: the list (PASSED FAILED))."
  (let ((*expect-results* (cons 0 0)))
    (funcall thunk)
    (destructuring-bind (passed . failed) *expect-results*
      (format t "~%~D/~D ~A passed~:[, ~D FAILED~;~*~].~%"
              passed (+ passed failed) title (zerop failed) failed)
      (values (zerop failed) (list passed failed)))))

(defun library-path (name)
  "The file NAME of library/hilbert-library/."
  (library-file (concatenate 'string "hilbert-library/" name)))

(defun zf-library-path (name)
  "The file NAME of library/zf-library/."
  (library-file (concatenate 'string "zf-library/" name)))

(defun with-modules (ledger &rest names)
  "LEDGER extended by the files NAMES of library/hilbert-library/."
  (load-files (mapcar #'library-path names) ledger))

(defun base-system-files ()
  "Language, logic, equality, descriptions: the foundation without the
defined connectives."
  (mapcar #'library-file (butlast *foundation-systems*)))

(defun base-system-spec ()
  "The directives of BASE-SYSTEM-FILES, in loading order."
  (mapcan #'read-system-spec-from-file (base-system-files)))

(defun fol-kernel (&key arithmetic)
  "A fresh ledger holding classical first-order logic with equality and,
with ARITHMETIC, 00-peano-arithmetic.system on top. Seed vocabulary: atomic
symbols A-H, variables v0-v5."
  (let ((ledger (load-files (base-system-files))))
    (if arithmetic (with-modules ledger "00-peano-arithmetic.system") ledger)))

(defun fol-deduction-rules (&optional (clauses (read-forms-from-file (library-path "00-classical-logic.deduction"))))
  "The Deduction Theorem of the base system, or the one CLAUSES give."
  (add-deduction-clauses (make-deduction-rules) clauses (fol-kernel)))

(defparameter *fol-deduction-rules* (fol-deduction-rules))

(defun extend-by-deduction (ledger name hyp-formula raw-proof &optional (log (silent-log)))
  "CHECK-AND-EXTEND-BY-DEDUCTION with the base system's rules."
  (check-and-extend-by-deduction ledger *fol-deduction-rules* name hyp-formula raw-proof log))

(defun source-refused-p (commands ledger &optional (rules *fol-deduction-rules*))
  "T iff the COMMANDS of a .proof file cannot be made into theorems."
  (handler-case (progn (replay-source commands ledger rules) nil)
    (error () t)))
