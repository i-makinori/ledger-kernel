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

(defparameter *foundation-systems*
  '("00-fol-language.system" "00-classical-logic.system" "00-equality.system"
    "00-description.system" "00-connectives.system")
  "Classical first-order logic with equality, descriptions and connectives.")

(defun system-file (name)
  "The file NAME of tests/systems/, a copy of the library's: the kernel has no
logic of its own, and its tests need one."
  (asdf:system-relative-pathname :ledger-kernel (concatenate 'string "tests/systems/" name)))

(defun with-systems (ledger &rest names)
  "LEDGER extended by the files NAMES of tests/systems/."
  (load-files (mapcar #'system-file names) ledger))

(defun base-system-files ()
  "Language, logic, equality, descriptions: the foundation without the
defined connectives."
  (mapcar #'system-file (butlast *foundation-systems*)))

(defun base-system-spec ()
  "The directives of BASE-SYSTEM-FILES, in loading order."
  (mapcan #'read-system-spec-from-file (base-system-files)))

(defun fol-kernel (&key arithmetic)
  "A fresh ledger holding classical first-order logic with equality and,
with ARITHMETIC, 00-peano-arithmetic.system on top. Seed vocabulary: atomic
symbols A-H, variables v0-v5."
  (let ((ledger (load-files (base-system-files))))
    (if arithmetic (with-systems ledger "00-peano-arithmetic.system") ledger)))

;;; The kernel's tests use neither the library nor the prover. The few lemmas
;;; they cite are kept in lemmas.ledger, as the plain proofs the prover made.

(defparameter *lemmas*
  (read-forms-from-file (asdf:system-relative-pathname :ledger-kernel "tests/lemmas.ledger"))
  "The commands (:th NAME PROOF) of tests/lemmas.ledger.")

(defun with-lemmas (ledger &rest names)
  "LEDGER with the theorems NAMES of tests/lemmas.ledger, and those they cite,
unless it has them already."
  (reduce (lambda (ledger name)
            (let ((command (find name *lemmas* :key #'second)))
              (cond ((derived-entries name ledger) ledger)
                    (command
                     (replay-command
                      (apply #'with-lemmas ledger
                             (loop for line in (third command)
                                   when (eq (line-role line) :th) collect (car (line-by line))))
                      command))
                    (t ledger))))      ; the test's own theorem, or a mistake the kernel reports
          names :initial-value ledger))

(defun logic-ledger (ledger)
  "LEDGER with the propositional and existential lemmas of lemmas.ledger."
  (with-lemmas (declare-predicate-schema-symbol ledger 'p 1)
    'th-identity 'th-ex-falso 'th-modus-tollens 'th-hypothetical-syllogism 'th-dneg-elim
    'th-exists-intro 'th-exists-elim))

(defun db->named (x ledger)
  "A surface form of kernel form X, naming each binder with the first
declared variable of LEDGER that is neither free in its body nor the name
of an enclosing binder (a fresh %n if the declared ones run out)."
  (let ((candidates (sigma-variable-symbols ledger)))
    (labels ((pick (body outer)
               (or (find-if (lambda (v) (and (not (member v outer :test #'eq))
                                             (not (occurs-symbol-p v body))))
                            candidates)
                   (fresh-var (next-fresh-index body outer))))
             (conv (x env)
               (cond
                 ((bvar-p x) (or (nth (second x) env) x))
                 ((db-binder-p x)
                  (let ((v (pick (second x) env)))
                    (list (first x) v (conv (second x) (cons v env)))))
                 ((consp x) (cons (conv (car x) env) (conv (cdr x) env)))
                 (t x))))
      (conv x nil))))
