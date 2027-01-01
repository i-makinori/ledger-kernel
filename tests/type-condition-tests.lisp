;;;; type-condition-tests.lisp -- every type condition of every axiom is enforced
;;;; Part of the ledger-kernel/tests system (see ledger-kernel.asd).

(in-package :ledger-kernel)

;;; A forgotten condition in a .system file is silent: the rule is trusted
;;; as written. So each axiom is tried on one good instance, and then once
;;; per schematic place with a symbol of the wrong kind there. Removing a
;;; (wff? ?A) or (term? ?t) from the .system file makes the matching line
;;; below fail.

(defparameter *logic-axiom-instances*
  '(((II.1) (.to ?a (.to ?b ?a)) (?a wff) (?b wff))
    ((II.2) (.to (.to ?a (.to ?b ?c)) (.to (.to ?a ?b) (.to ?a ?c))) (?a wff) (?b wff) (?c wff))
    ((II.3) (.to (.to (.neg ?b) (.neg ?a)) (.to ?a ?b)) (?a wff) (?b wff))
    ((III.1 v1) (.to (.forall v0 ?a) ?a) (?a wff))
    ((III.1 ?t) (.to (.forall v0 (.eq v0 v0)) (.eq ?t ?t)) (?t term))
    ((III.1 ?t) (.to (.forall v0 (.eq v2 v2)) (.eq v2 v2)) (?t term))
    ((III.2) (.to (.forall v0 (.to ?a ?b)) (.to ?a (.forall v0 ?b))) (?a wff) (?b wff))
    ((IV.1) (.eq ?t ?t) (?t term))
    ((IV.2) (.to (.eq v0 ?t) (.to ?a ?a)) (?t term) (?a wff))
    ((IV.3) (.to (.eq ?s ?t) (.eq ?t ?s)) (?s term) (?t term))
    ((IV.4) (.to (.eq ?s ?t) (.to (.eq ?t ?u) (.eq ?s ?u))) (?s term) (?t term) (?u term)))
  "(BY FORMULA (PLACE KIND)...), one good instance per axiom.")

(defparameter *peano-axiom-instances*
  '(((P1) (.neg (.eq (S ?s) zero)) (?s term))
    ((P2) (.to (.eq (S ?s) (S ?t)) (.eq ?s ?t)) (?s term) (?t term))
    ((P3 v0 ?a) (.to ?a (.to (.forall v0 (.to ?a ?a)) (.forall v0 ?a))) (?a wff))
    ((P4) (.eq (+ ?s zero) ?s) (?s term))
    ((P5) (.eq (+ ?s (S ?t)) (S (+ ?s ?t))) (?s term) (?t term))
    ((P6) (.eq (* ?s zero) zero) (?s term))
    ((P7) (.eq (* ?s (S ?t)) (+ (* ?s ?t) ?s)) (?s term) (?t term))
    ((P8) (.to (.eq ?s ?t) (.eq (S ?s) (S ?t))) (?s term) (?t term))
    ((P9) (.to (.eq ?s ?t) (.to (.eq ?u ?v) (.eq (+ ?s ?u) (+ ?t ?v))))
     (?s term) (?t term) (?u term) (?v term))
    ((P10) (.to (.eq ?s ?t) (.to (.eq ?u ?v) (.eq (* ?s ?u) (* ?t ?v))))
     (?s term) (?t term) (?u term) (?v term))))

(defparameter *zf-axiom-instances*
  '(((ZF-SEPARATION)
     (.forall v0 (.exists v1 (.forall v2 (.iff (.in v2 v1) (.and (.in v2 v0) ?a)))))
     (?a wff))
    ((ZF-REPLACEMENT)
     (.forall v0 (.to (.forall v1 (.to (.in v1 v0) (.exists1 v2 ?a)))
                      (.exists v3 (.forall v1 (.to (.in v1 v0) (.exists v2 (.and (.in v2 v3) ?a)))))))
     (?a wff))))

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

(defun test-constants-are-not-variables (pa)
  "The constant ZERO must not pass for a variable: through Gen it would
give P(0) |- forall x. P(x)."
  (expect "Attack: Gen over the constant ZERO -- must reject"
          (check-k-proof '((0 (.eq (+ zero zero) zero) :axiom (P4))
                           (1 (.forall v0 (.eq (+ v0 v0) v0)) :ir (Gen 0 zero)))
                         pa)
          nil)
  (expect "Attack: IV.2 replacing the constant ZERO -- must reject"
          (check-k-proof '((0 (.to (.eq zero v0) (.to (.eq v1 zero) (.eq v1 v0))) :axiom (IV.2))) pa)
          nil)
  (expect "Attack: P3, induction on the constant ZERO -- must reject"
          (check-k-proof '((0 (.to (.eq zero zero)
                                   (.to (.forall v0 (.to (.eq v0 v0) (.eq (S v0) (S v0))))
                                        (.forall v0 (.eq v0 v0))))
                              :axiom (P3 zero (.eq zero zero))))
                         pa)
          nil))

(defun run-type-condition-self-tests ()
  "The type conditions of the axioms and of Gen."
  (let ((pa (fol-kernel :arithmetic t)))
    (expect-axiom-types-checked *logic-axiom-instances* pa)
    (expect-axiom-types-checked *peano-axiom-instances* pa)
    (test-constants-are-not-variables pa))
  (expect-axiom-types-checked
   *zf-axiom-instances*
   (reduce (lambda (ledger path) (bootstrap-kernel-from-spec-file path :ledger ledger))
           (list (library-path "00-connectives.system")
                 (asdf:system-relative-pathname :ledger-kernel "library/zf-library/00-zf.system"))
           :initial-value (base-system-ledger)))
  (format t "~%Type-condition self-tests complete.~%"))
