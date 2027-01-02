;;;; framework.lisp -- minimal self-test framework
;;;; The system ledger-kernel/test-framework. ledger-math-library and
;;;; ledger-tools test themselves with it too, so nothing here may depend on a
;;;; particular logic; that is in fixtures.lisp.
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

;;; --- What the tests ask ----------------------------------------------------

(defun commands-refused-p (commands ledger)
  "T iff replaying COMMANDS (the content of a .ledger file) onto LEDGER
signals an error."
  (handler-case (progn (ledger-from-commands commands :ledger ledger) nil)
    (error () t)))

(defun spec-refused-p (spec &optional ledger)
  "T iff BOOTSTRAP-KERNEL-FROM-SPEC refuses SPEC (on LEDGER)."
  (handler-case (progn (bootstrap-kernel-from-spec spec :ledger ledger) nil)
    (error () t)))

(defun load-error (thunk)
  "The message of the error THUNK signals, or NIL."
  (handler-case (progn (funcall thunk) nil) (error (e) (princ-to-string e))))

(defun with-changed-directive (specs old new)
  "SPECS with the directive OLD replaced by NEW (removed if NIL)."
  (loop for directive in specs
        if (not (equal (second directive) old)) collect directive
          else if new collect new))

(defun same-formula-p (ledger f g)
  "T iff F and G are the same formula to the kernel (after expanding
abbreviations and naming bound variables away)."
  (equal (named->db f ledger) (named->db g ledger)))

(defun expect-axiom-types-checked (instances ledger)
  "For each of INSTANCES: the good instance is accepted, and it is rejected
with any one place holding an undeclared symbol or one of the other kind."
  (loop for (by formula . places) in instances
        for good = (loop for (place kind) in places
                         for wff in '(A B C D) for term in '(v2 v3 v4 v5)
                         collect (cons place (if (eq kind 'wff) wff term)))
        do (flet ((accepted-p (values)
                    (check-k-proof (list (list 0 (sublis values formula) :axiom (sublis values by)))
                                   ledger)))
             (expect (format nil "~A: a well-typed instance" (car by)) (accepted-p good) t)
             (loop for (place kind) in places
                   do (expect (format nil "Attack: ~A with ~A not a ~(~A~) -- must reject"
                                      (car by) place kind)
                              (or (accepted-p (acons place 'undeclared good))
                                  (accepted-p (acons place (if (eq kind 'wff) 'v2 'A) good)))
                              nil)))))
