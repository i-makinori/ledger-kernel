;;;; deduction-rules.lisp -- how the Deduction Theorem is carried out in a logic

(in-package :ledger-kernel)

;;; Whether Gamma, H |- A gives Gamma |- H -> A depends on a system's rules.
;;; A .deduction file beside the .system file says how each step of a proof is
;;; rewritten (library/hilbert-library/00-classical-logic.deduction):
;;;
;;;   (:discharge (@vdash ?H ?A) (.to ?H ?A))
;;;   (:case NAME CONDITIONS (PREMISE-PATTERNS EXTRA-PATTERNS :=> CONCLUSION)
;;;          (:proof LINES))
;;;
;;; (@VDASH H A) says "line A of the proof, which depends on the hypothesis H
;;; being discharged, becomes Gamma |- H -> A". :DISCHARGE says how that is
;;; written as a formula. Each :CASE is a matching rule, used like an
;;; inference rule (type and side conditions included), for one way a line
;;; can arise:
;;;   NAME = an irule name   -- a line made by that irule from lines that
;;;                             depend on H, e.g. Gen with ?x not free in ?H;
;;;   NAME = :ASSUMPTION     -- a :HYP line that is H itself;
;;;   NAME = :INDEPENDENT    -- a line that does not depend on H.
;;; A line made by an irule with no case cannot be discharged, so a rule
;;; such as an unrestricted Gen keeps Gamma, P(x) |- forall x P(x) from
;;; becoming Gamma |- P(x) -> forall x P(x).
;;;
;;; LINES is the case's own proof, in the system and written with the case's
;;; pattern variables, of the conclusion's H -> C from the premises' H -> P.
;;; Its lines are (LABEL FORMULA ROLE BY) as in any proof, where BY may refer
;;; to
;;;   :PREMISE-0, :PREMISE-1, ...  the line proving H -> (the i-th premise)
;;;   :LINE                         the original line itself (for :INDEPENDENT)
;;; and to the template's own labels.
;;;
;;; Nothing here is trusted. A case only says how to write out a piece of an
;;; ordinary proof; a wrong one can make a discharge fail, never make a false
;;; theorem pass the kernel.

(defstruct (deduction-rules (:constructor make-deduction-rules (&optional discharge cases)))
  "DISCHARGE is (SEQUENT-PATTERN FORMULA-PATTERN) or NIL. CASES are rules in
the form of ledger entries, though in no ledger, with the payload (NAME
CONDITIONS (FORM PROOF-LINES))."
  (discharge nil :read-only t) (cases nil :read-only t))

(defun sequent (hyp formula) (list :vdash hyp formula))

(defun sequent-pattern-p (x)
  (and (proper-list-p x) (= (length x) 3) (eq (car x) :vdash)))

(defun add-discharge (rules ledger sequent formula)
  "RULES with (:discharge SEQUENT FORMULA)."
  (unless (and (sequent-pattern-p sequent) (pat-var-p (second sequent)) (pat-var-p (third sequent)))
    (error ":DISCHARGE needs (@vdash ?H ?A), got ~S." sequent))
  (when (deduction-rules-discharge rules)
    (error "The Deduction Theorem's :DISCHARGE is already given."))
  (let ((formula (expand-abbreviations formula ledger :pattern t)))
    (check-meta-forms-declared "the :DISCHARGE" nil (list formula) ledger)
    (make-deduction-rules (list sequent formula) (deduction-rules-cases rules))))

(defun add-deduction-case (rules ledger name conditions form &optional proof-clause)
  "RULES with (:case NAME CONDITIONS FORM PROOF-CLAUSE)."
  (unless (and (= (length form) 4) (eq (third form) :=>)
               (listp (first form)) (every #'sequent-pattern-p (first form))
               (listp (second form))
               (sequent-pattern-p (fourth form)))
    (error "Deduction case ~S must have the form (((@vdash ?H ?A)...) EXTRAS :=> (@vdash ?H ?C)), ~
            got ~S." name form))
  (unless (and (consp proof-clause) (eq (car proof-clause) :proof)
               (consp (second proof-clause)) (null (cddr proof-clause)))
    (error "Deduction case ~S needs its proof, (:proof (LINE...)); got ~S." name proof-clause))
  (multiple-value-bind (conditions form)
      (normalize-rule "the deduction case" name conditions (list form (second proof-clause)) ledger)
    (make-deduction-rules (deduction-rules-discharge rules)
                          (append (deduction-rules-cases rules)
                                  (list (%make-entry 0 'deduction-case
                                                     (list name conditions (first form) (second form))
                                                     nil nil))))))

(defun add-deduction-clauses (rules clauses ledger)
  "RULES with the CLAUSES of a .deduction file, written for LEDGER's system."
  (reduce (lambda (rules clause)
            (destructuring-bind (op . args) (subst :vdash '@vdash clause)
              (case op
                (:discharge (apply #'add-discharge rules ledger args))
                (:case (apply #'add-deduction-case rules ledger args))
                (t (error "Unknown clause ~S of a .deduction file." clause)))))
          clauses :initial-value rules))

(defun discharge-formula (hyp conclusion rules)
  "The formula that Gamma |- HYP -> CONCLUSION is written as, per RULES."
  (destructuring-bind (sequent-pattern formula-pattern)
      (or (deduction-rules-discharge rules)
          (error "No .deduction file says how this system writes H -> A."))
    (instantiate-with-binds formula-pattern
                            (match-template sequent-pattern (sequent hyp conclusion)))))

(defun apply-deduction-case (name hyp premises extras conclusion rules ledger open-hyps)
  "Apply the first case NAME that yields (@VDASH HYP CONCLUSION) from
(@VDASH HYP P) for each P in PREMISES, and EXTRAS: (VALUES bindings
proof-lines), or NIL if none does."
  (let ((next (next-fresh-index hyp premises extras conclusion))
        (premises (mapcar (lambda (p) (sequent hyp p)) premises)))
    (dolist (e (remove name (deduction-rules-cases rules) :key #'entry-rule-name :test-not #'eq))
      (let ((binds (apply-rule e premises extras (sequent hyp conclusion) ledger open-hyps next)))
        (when binds
          (return (values binds (fourth (entry-payload e)))))))))

(defun instantiate-template-term (x binds)
  "Template formula or argument X under BINDS: meta-constructors computed,
pattern variables replaced, pattern binders closed."
  (instantiate-with-binds (expand-meta-constructors x binds) binds))
