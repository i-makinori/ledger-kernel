;;;; predicate-schema-tests.lisp -- predicate schema symbols and :INST
;;;; Part of the ledger-kernel/tests system (see ledger-kernel.asd).

(in-package :ledger-kernel)

(defun test-predicate-schema-declarations (ledger)
  "Declaring P/1 and R/2; formation of their applications; freshness."
  (let* ((ledger (declare-predicate-schema-symbol ledger 'p 1))
         (ledger (declare-predicate-schema-symbol ledger 'r 2)))
    (expect "(p v0) is a wff" (judgement? 'wff? '(p v0) ledger) t)
    (expect "(p (.iota v1 (.eq v1 v2))) is a wff (any term as argument)"
            (judgement? 'wff? '(p (.iota v1 (.eq v1 v2))) ledger) t)
    (expect "(r v0 v1) is a wff" (judgement? 'wff? '(r v0 v1) ledger) t)
    (expect "Attack: (p v0 v1) -- wrong arity -- is not a wff" (judgement? 'wff? '(p v0 v1) ledger) nil)
    (expect "Attack: (p A) -- a wff, not a term, as argument -- is not a wff" (judgement? 'wff? '(p A) ledger) nil)
    (expect "Attack: (s v0) with S undeclared is not a wff" (judgement? 'wff? '(s v0) ledger) nil)
    (expect "v0 is free in (p v0)" (meta-not-free-in? nil 'v0 '(p v0)) nil)
    (expect "v0 is not free in (.forall v0 (p v0))" (meta-not-free-in? nil 'v0 (named->db '(.forall v0 (p v0)) ledger)) t)
    (expect "Attack: declaring P a second time -- must error"
            (handler-case (progn (declare-predicate-schema-symbol ledger 'p 1) :declared)
              (error () :refused))
            :refused)
    (expect "Attack: declaring P as an atomic-wff symbol too -- must error"
            (handler-case (progn (declare-atomic-wff-symbol ledger 'p) :declared)
              (error () :refused))
            :refused)
    (expect "Attack: arity 0 -- must error"
            (handler-case (progn (declare-predicate-schema-symbol ledger 'z0 0) :declared)
              (error () :refused))
            :refused)
    ledger))

(defun test-predicate-schema-soundness (ledger)
  "A lemma whose correctness depends on a variable NOT occurring in P:
from P(v1) conclude forall v0. P(v1) (Gen, v0 not free in the
hypothesis). Instances that respect that are accepted; an instance that
puts v0 into P is rejected, however it is requested."
  (let ((ledger (with-lemmas ledger 'th-test-vacuous-gen)))
    (expect "vacuous Gen lemma at P(y) := y = y"
            (check-k-proof '((0 (.to (.eq v1 v1) (.forall v0 (.eq v1 v1))) :th (th-test-vacuous-gen)))
                           ledger)
            t)
    (expect "Attack: vacuous Gen lemma at P(y) := v0 = y (v0 captured) -- must reject"
            (check-k-proof '((0 (.to (.eq v0 v1) (.forall v0 (.eq v0 v1))) :th (th-test-vacuous-gen)))
                           ledger)
            nil)
    (expect "Attack: the same capture requested explicitly via :inst -- must reject"
            (check-k-proof '((0 (.to (.eq v0 v1) (.forall v0 (.eq v0 v1)))
                                :th (th-test-vacuous-gen :inst ((p (v2) (.eq v0 v2))))))
                           ledger)
            nil)
    (expect "Attack: :inst replacing the Gen variable v0 by a non-variable -- must reject"
            (check-k-proof '((0 (.to (.eq v2 v1) (.forall (.iota v3 (.eq v3 v3)) (.eq v2 v1)))
                                :th (th-test-vacuous-gen :inst ((v0 (.iota v3 (.eq v3 v3)))))))
                           ledger)
            nil)
    ledger))

(defun run-predicate-schema-self-tests ()
  "Predicate schema symbols and :INST."
  (let* ((ledger (connectives-ledger))
         (ledger (test-predicate-schema-declarations ledger)))
    (test-predicate-schema-soundness ledger))
  (format t "~%Predicate-schema self-tests complete.~%"))
