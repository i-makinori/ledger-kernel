;;;; judgement.lisp -- what is well-formed, and when a rule applies

(in-package :ledger-kernel)

;;; (judgement? kind expr ledger), for KIND one of WFF?, TERM?, VAR?, is T
;;; iff EXPR is a declared symbol of that kind or some formation rule of
;;; KIND matches it under bindings satisfying the rule's side conditions.
;;; A side condition is a judgement such as (wff? ?A), or an @-tagged
;;; meta-form such as (@not-free-in? ?x ?A) computed by meta.lisp.
;;;
;;; The checker passes along:
;;;   OPEN-HYPS  Gamma, the hypotheses open here, for the meta-predicates;
;;;   NEXT       a number with %NEXT and above fresh for everything in play;
;;;   SEEN       the goals (KIND . EXPR) in progress at a formation rule that
;;;              is not structural (vocabulary.lisp). A repeated one fails:
;;;              any loop passes through such a rule, so none is endless.

(defun %judgement? (kind expr ledger &optional open-hyps (next (next-fresh-index expr)) seen)
  "T iff the locally closed kernel form EXPR holds as a KIND judgement.
The answer for a compound EXPR is remembered: it depends on EXPR and the
vocabulary alone, unless a formation rule mentions an @-form, which could
depend on the open hypotheses."
  (if (and (consp expr) (null seen) (vocabulary-plain-p (ledger-vocabulary ledger)))
      (remembered (list kind expr (vocabulary-latest (ledger-vocabulary ledger)))
                  (lambda () (formed-p kind expr ledger open-hyps next seen)))
      (formed-p kind expr ledger open-hyps next seen)))

(defun formed-p (kind expr ledger open-hyps next seen)
  "%JUDGEMENT?, worked out."
  (or (declared-judgement-p kind expr ledger open-hyps next seen)
      (loop for (e . structural-p) in (formations-for kind expr ledger)
              thereis (if structural-p
                          (formation-applies-p e expr ledger open-hyps next seen)
                          (let ((goal (cons kind expr)))
                            (and (not (member goal seen :test #'equal))
                                 (formation-applies-p e expr ledger open-hyps next
                                                      (cons goal seen))))))))

(defun formation-applies-p (e expr ledger open-hyps next seen)
  "T iff formation rule E makes EXPR well-formed."
  (destructuring-bind (name conditions (kind pattern)) (entry-payload e)
    (declare (ignore name kind))
    (let ((binds (match-template pattern expr (fresh-binds next))))
      (and (not (match-fail-p binds))
           (conditions-hold-p conditions binds ledger open-hyps seen)))))

(defun judgement? (kind expr ledger)
  "As %JUDGEMENT?, for EXPR as written (CONTAINS-KERNEL-FORM-P)."
  (and (not (contains-kernel-form-p expr))
       (let ((expr (named->db expr ledger)))
         (and (locally-closed-p expr)
              (%judgement? kind expr ledger)))))

(defun declared-judgement-p (kind expr ledger open-hyps next seen)
  "T when the judgement holds because of a declaration: an atomic wff is a
wff, a variable is a var and a term, and a predicate schema applied to the
right number of terms is a wff. There is no generic formation rule such as
(wff? ?A), which would match any expression."
  (and (if (symbolp expr)
           (case kind
             (wff? (atomic-wff-symbol-p expr ledger))
             ((var? term?) (variable-p expr ledger)))
           (let ((arity (and (eq kind 'wff?) (consp expr)
                             (predicate-schema-arity (car expr) ledger))))
             (and arity
                  (proper-list-p (cdr expr))
                  (= (length (cdr expr)) arity)
                  (every (lambda (arg) (%judgement? 'term? arg ledger open-hyps next seen))
                         (cdr expr)))))
       t))

(defun conditions-hold-p (conditions binds ledger open-hyps &optional seen)
  "T iff every one of a rule's side CONDITIONS holds under BINDS."
  (let ((next (next-fresh binds)))
    (every (lambda (condition)
             (destructuring-bind (head . args) condition
               (if (at-symbol-p head)
                   (apply (or (meta-predicate head) (error "Unknown meta-predicate: ~S" head))
                          open-hyps
                          (mapcar (lambda (a) (instantiate-with-binds a binds)) args))
                   (%judgement? head (instantiate-with-binds (first args) binds)
                                ledger open-hyps next seen))))
           conditions)))

;;; --- Applying a rule -------------------------------------------------------------
;;;
;;; An axiom's form is (EXTRAS CONCLUSION); that of an inference rule is
;;; (PREMISES EXTRAS :=> CONCLUSION). Extras are literal values given by the
;;; citation, such as the term in (III.1 v2) or the variable in (Gen 0 v0).

(defun rule-patterns (e)
  "(VALUES premise-patterns extra-patterns conclusion-pattern) of rule E."
  (let ((form (third (entry-payload e))))
    (if (eq (entry-kind e) 'axiom)
        (values nil (first form) (second form))
        (values (first form) (second form) (fourth form)))))

(defun apply-rule (e premises extras conclusion ledger open-hyps next)
  "The bindings under which rule E yields CONCLUSION from PREMISES and
EXTRAS with its side conditions satisfied, or NIL. Patterns are matched in
that order, so that a meta-constructor in the conclusion, e.g. III.1's
(@subst ?x ?t ?A), finds its arguments bound: no unification is needed."
  (multiple-value-bind (premise-pats extra-pats conclusion-pat) (rule-patterns e)
    (let ((binds (match-template conclusion-pat conclusion
                                 (match-templates extra-pats extras
                                                  (match-templates premise-pats premises
                                                                   (fresh-binds next))))))
      (and (not (match-fail-p binds))
           (conditions-hold-p (second (entry-payload e)) binds ledger open-hyps)
           binds))))
