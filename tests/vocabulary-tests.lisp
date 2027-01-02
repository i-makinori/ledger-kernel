;;;; vocabulary-tests.lisp -- one symbol, one role; the text checked is the text shown
;;;; Part of the ledger-kernel/tests system (see ledger-kernel.asd).

(in-package :ledger-kernel)

(defun commands-refused-p (commands ledger)
  "T iff replaying COMMANDS (the content of a .ledger file) onto LEDGER
signals an error."
  (handler-case (progn (ledger-from-commands commands :ledger ledger) nil)
    (error () t)))

(defparameter *zero-as-variable-attack*
  '((:declare-variable-symbol zero)
    (:th boom
     ((0 (.neg (.eq (S v0) zero)) :axiom (P1))
      (1 (.forall zero (.neg (.eq (S v0) zero))) :ir (Gen 0 zero))
      (2 (.to (.forall zero (.neg (.eq (S v0) zero))) (.neg (.eq (S v0) (S v0))))
         :axiom (III.1 (S v0)))
      (3 (.neg (.eq (S v0) (S v0))) :ir (MP 2 1)))))
  "A .ledger file that makes the constant ZERO a variable and so refutes
S v0 = S v0, an instance of IV.1. Accepted before FORMATION-CONSTANT-P.")

(defun test-language-constants-are-not-declarable ()
  (let ((pa (fol-kernel :arithmetic t)))
    (expect "Attack: a .ledger file declaring ZERO a variable, to prove S x /= S x -- must error"
            (commands-refused-p *zero-as-variable-attack* pa) t)
    (dolist (sym '(zero S + *))
      (expect (format nil "Attack: declaring the constant ~A a variable -- must error" sym)
              (commands-refused-p `((:declare-variable-symbol ,sym)) pa) t)
      (expect (format nil "Attack: declaring the constant ~A an atomic wff -- must error" sym)
              (commands-refused-p `((:declare-atomic-wff-symbol ,sym)) pa) t)
      (expect (format nil "Attack: declaring the constant ~A a predicate schema -- must error" sym)
              (commands-refused-p `((:declare-predicate-schema-symbol ,sym 1)) pa) t))
    (expect "an unused symbol can still be declared a variable"
            (commands-refused-p '((:declare-variable-symbol x9)) pa) nil)
    (expect "Attack: a .system file declaring ZERO a variable -- must error"
            (spec-refused-p '((:variable-symbols zero)) pa) t)
    (expect "Attack: a .system file declaring the atomic wff A a variable -- must error"
            (spec-refused-p '((:variable-symbols A)) pa) t)
    (expect "a .system file may repeat a declaration"
            (spec-refused-p '((:variable-symbols v0) (:atomic-wff-symbols A)) pa) nil)))

(defun test-system-loaded-after-a-ledger ()
  "The same confusion in the other order: an untrusted .ledger first, the
trusted .system on top."
  (let ((pa-spec (read-system-spec-from-file (library-path "00-peano-arithmetic.system"))))
    (expect "Peano arithmetic loads on the base system" (spec-refused-p pa-spec (fol-kernel)) nil)
    (expect "Attack: ... after a .ledger declared ZERO a variable -- must error"
            (spec-refused-p pa-spec (declare-variable-symbol (fol-kernel) 'zero)) t)
    (expect "Attack: ... after S was declared a predicate schema, so that (S v0) is a term and a formula -- must error"
            (spec-refused-p pa-spec (declare-predicate-schema-symbol (fol-kernel) 's 1)) t)
    (expect "Attack: ... after ZERO was declared an atomic wff -- must error"
            (spec-refused-p pa-spec (declare-atomic-wff-symbol (fol-kernel) 'zero)) t)
    (expect "Attack: ... after S was defined as an abbreviation, S x := x -- must error"
            (spec-refused-p pa-spec (bootstrap-kernel-from-spec '((:abbreviation (S ?x) ?x))
                                                                :ledger (fol-kernel)))
            t)))

(defun test-written-text-is-what-is-checked ()
  (let ((pa (fol-kernel :arithmetic t))
        (ledger (fol-kernel)))
    (expect "a binder without its variable is not a written formula"
            (judgement? 'wff? '(.forall (.eq v0 v0)) ledger) nil)
    ;; Kernel form: forall x. not forall y. y = 0, which is true. The text
    ;; says "forall v0. not [...] v0 = 0", which is false at v0 = 0.
    (flet ((proof (inner-binder)
             `((0 (.to (.forall v1 (.eq v1 zero)) (.eq (S zero) zero)) :axiom (III.1 (S zero)))
               (1 (.neg (.eq (S zero) zero)) :axiom (P1))
               (2 (.to (.to (.forall v1 (.eq v1 zero)) (.eq (S zero) zero))
                       (.to (.neg (.eq (S zero) zero)) (.neg (.forall v1 (.eq v1 zero)))))
                  :hyp nil)
               (3 (.to (.neg (.eq (S zero) zero)) (.neg (.forall v1 (.eq v1 zero)))) :ir (MP 2 0))
               (4 (.neg (.forall v1 (.eq v1 zero))) :ir (MP 3 1))
               (5 (.forall v0 (.neg ,inner-binder)) :ir (Gen 4 v0)))))
      (expect "forall v0. not forall v1. v1 = 0, with both variables named"
              (check-k-proof (proof '(.forall v1 (.eq v1 zero))) pa) t)
      (expect "Attack: the same with the inner binder unnamed, reading v0 = 0 -- must reject"
              (check-k-proof (proof '(.forall (.eq v0 zero))) pa) nil))
    (let ((connectives (bootstrap-kernel-from-spec-file (library-path "00-connectives.system")
                                                        :ledger ledger)))
      ;; Read as a substitution, (forall v0. v0 = v1)[v0/v1] is
      ;; forall z. z = v0; computed naively it is forall v0. v0 = v0.
      (expect "Attack: a written @subst inside an abbreviation, computed with capture -- must reject"
              (check-k-proof '((0 (.or (@subst v1 v0 (.forall v0 (.eq v0 v1)))
                                       (@subst v1 v0 (.forall v0 (.eq v0 v1))))
                                  :hyp nil))
                             connectives)
              nil))
    (expect "Attack: a proof without lines -- must reject" (check-k-proof nil ledger) nil)
    (expect "Attack: a theorem with an empty proof -- must error"
            (commands-refused-p '((:th th-nothing ())) ledger) t)))

(defun run-vocabulary-self-tests ()
  "Symbols keep one role, and the kernel checks the text it is shown."
  (test-language-constants-are-not-declarable)
  (test-system-loaded-after-a-ledger)
  (test-written-text-is-what-is-checked)
  (format t "~%Vocabulary self-tests complete.~%"))
