;;;; meta-theorem.lisp -- meta-theorems declared by a .system file

(in-package :ledger-kernel)

;;; A meta-theorem is a fact about the proofs of a system, not a formula
;;; of it. Whether it holds depends on the system's rules, so the kernel
;;; does not assume any: a .system file states the ones it relies on,
;;; with the matching rules that say when each applies, and a system that
;;; states none simply cannot use them. The only one so far is the
;;; Deduction Theorem (deduction.lisp):
;;;
;;;   (:meta-theorem deduction
;;;     (:discharge (@vdash ?H ?A) (.to ?H ?A))
;;;     (:case NAME CONDITIONS (PREMISE-PATTERNS EXTRA-PATTERNS :=> CONCLUSION))
;;;     ...)
;;;
;;; (@VDASH H A) is the meta-level statement "line A of the proof, which
;;; depends on the hypothesis H being discharged, becomes Gamma |- H -> A".
;;; :DISCHARGE says how that is written as a formula of the system. Each
;;; :CASE is a matching rule, checked like an inference rule (type
;;; conditions and side conditions included), for one way a line can
;;; arise:
;;;   NAME = an irule name   -- a line made by that irule from lines that
;;;                             depend on H, e.g. Gen with ?x not free in ?H;
;;;   NAME = :ASSUMPTION     -- a :HYP line that is H itself;
;;;   NAME = :INDEPENDENT    -- a line that does not depend on H.
;;; A line made by an irule with no case cannot be discharged, so a rule
;;; such as an unrestricted Gen keeps Gamma, P(x) |- forall x P(x) from
;;; becoming Gamma |- P(x) -> forall x P(x).
;;;
;;; Both kinds of entry are :PRIMITIVE and trusted like axioms: a case
;;; claims that the textbook induction step for that rule goes through in
;;; this system. What the kernel checks is that every line of every
;;; discharged proof is covered by a case whose conditions hold.

(defun deduction-discharge-entry (ledger)
  "The DEDUCTION-DISCHARGE entry of LEDGER (the first, if several), or NIL
when the system assumes no Deduction Theorem."
  (first (entries-of-kind 'deduction-discharge ledger)))

(defun discharge-formula (hyp conclusion ledger)
  "The formula Gamma |- HYP -> CONCLUSION is written as in LEDGER's system,
per its :DISCHARGE declaration, or NIL if it has none."
  (let ((e (deduction-discharge-entry ledger)))
    (when e
      (destructuring-bind (vdash-pattern formula-pattern) (entry-payload e)
        (let ((binds (match-template vdash-pattern (list '@vdash hyp conclusion))))
          (and (not (match-fail-p binds))
               (instantiate-with-binds formula-pattern binds)))))))

(defun apply-deduction-case (name hyp premises extras conclusion ledger open-hyps)
  "Apply the first deduction case NAME that yields (@VDASH HYP CONCLUSION)
from (@VDASH HYP P) for each P in PREMISES, and EXTRAS: (VALUES bindings
proof-template), or NIL if none does. The template is NIL if the case has
none."
  (flet ((sequent (formula) (list '@vdash hyp formula)))
    (let ((next (next-fresh-index hyp premises extras conclusion)))
      (dolist (e (entries-named name '(deduction-case) ledger))
        (let ((binds (apply-rule e (mapcar #'sequent premises) extras (sequent conclusion)
                                 ledger open-hyps next)))
          (when binds
            (return (values binds (fourth (entry-payload e))))))))))

;;; --- Proof templates: turning a discharge into a real proof ---------------
;;;
;;; A case may carry its own meta-proof, (:proof LINES): a short proof in
;;; the system, written with the case's pattern variables, that derives the
;;; conclusion's discharge (H -> C) from the premises' (H -> P). Its lines
;;; are (LABEL FORMULA ROLE BY) as in any proof, where BY may refer to
;;;   :PREMISE-0, :PREMISE-1, ...  the line proving H -> (the i-th premise)
;;;   :LINE                         the original line itself (for :INDEPENDENT)
;;; and to the template's own labels. With a template for every case a
;;; proof uses, a TH-DED is expanded into an ordinary proof of
;;; Gamma |- H -> PHI and checked as one (deduction.lisp): the Deduction
;;; Theorem is then not trusted for it at all.

(defun instantiate-template-term (x binds)
  "Template formula or argument X under BINDS: meta-constructors computed,
pattern variables replaced, pattern binders closed."
  (instantiate-with-binds (expand-meta-constructors x binds) binds))
