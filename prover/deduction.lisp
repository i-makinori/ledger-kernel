;;;; deduction.lisp -- the Deduction Theorem, carried out on a proof

(in-package :ledger-kernel)

;;; |- is a relation between proofs and formulas; -> is a symbol inside a
;;; formula. The Deduction Theorem is the operation that leads from one to
;;; the other, from a proof of Gamma, H |- PHI to one of Gamma |- H -> PHI.
;;; It belongs to the meta level. The kernel does not know it; here it is
;;; carried out line by line, the textbook way:
;;;   - a line that does not depend on H is kept as it is, and, when a later
;;;     step needs H -> A, the :INDEPENDENT template derives it;
;;;   - H itself becomes the :ASSUMPTION template's H -> H;
;;;   - a line made by an irule from lines that depend on H becomes that
;;;     irule's template, from the H -> P of its premises;
;;;   - a theorem T: P |- C cited from lines that depend on H is not opened.
;;;     Its implication, the theorem |- P -> C, is cited instead, which
;;;     depends on nothing, and detached from P by MP.
;;; The templates come from a .deduction file (deduction-rules.lisp); an
;;; irule without one cannot be used on a line that depends on H.
;;;
;;; The implication of T is itself made by this operation and admitted as the
;;; theorem T/IMP.
;;;
;;; A formula is derived once however often it is needed, and steps that the
;;; conclusion does not use are left out. What comes out is an ordinary proof,
;;; which enters a ledger through CHECK-AND-EXTEND like any other. So nothing
;;; in this file is trusted, and the Deduction Theorem is assumed nowhere.
;;;
;;; The expansion is a fold over the lines. Its accumulator is an immutable
;;; DRAFT, and what is known about each source line is a STAGE.

(defstruct (draft (:constructor make-draft (rules ledger &optional lines (count 0) numbers)))
  "LINES written so far, newest first, numbered 1..COUNT. NUMBERS maps each
formula derived to its line, so that none is derived twice. LEDGER is what
the lines cite: the given one, with the implications added on the way."
  (rules nil :read-only t)
  (ledger nil :read-only t)
  (lines nil :read-only t) (count 0 :read-only t) (numbers nil :read-only t))

(defstruct (stage (:constructor make-stage (formula kept implication)))
  "A source line: its FORMULA, and the draft's line for the formula itself
(KEPT, if it does not depend on H) or for H -> FORMULA (IMPLICATION)."
  (formula nil :read-only t) (kept nil :read-only t) (implication nil :read-only t))

(defun fail-expansion (&rest reason)
  (throw 'expand-deduction (values nil reason)))

(defun draft-line (draft formula role by)
  "(VALUES new-draft number) of a line for FORMULA: one already derived, or
a new one. A hypothesis is always written, and never stands in for a
derivation, so that the conclusion is a derived line."
  (let ((known (tree-get (draft-numbers draft) formula))
        (number (1+ (draft-count draft)))
        (hyp-p (eq role :hyp)))
    (if (and known (not hyp-p))
        (values draft known)
        (values (make-draft (draft-rules draft) (draft-ledger draft)
                            (cons (list number formula role by) (draft-lines draft))
                            number
                            (if hyp-p
                                (draft-numbers draft)
                                (tree-put (draft-numbers draft) formula number)))
                number))))

(defun template-reference (x premises line)
  "The draft line a template's argument X names: :PREMISE-i or :LINE."
  (let ((i (and (keywordp x) (symbol-number x "PREMISE-"))))
    (cond (i (nth i premises))
          ((eq x :line) line))))

(defun draft-case (draft case hyp premises premise-lines extras formula open-hyps &optional line)
  "(VALUES new-draft number-of-H->FORMULA): unless it is already there, write
out the template of CASE. PREMISE-LINES are the draft's lines for H -> each
premise, LINE the one for FORMULA itself (for :INDEPENDENT)."
  (let* ((ledger (draft-ledger draft))
         (rules (draft-rules draft))
         (known (tree-get (draft-numbers draft) (discharge-formula hyp formula rules))))
    (if known
        (values draft known)
        (multiple-value-bind (binds template)
            (apply-deduction-case case hyp premises extras formula rules ledger open-hyps)
          (unless binds (fail-expansion :no-case case))
          (labels ((argument (x labels)
                     (or (template-reference x premise-lines line)
                         (cdr (assoc x labels :test #'equal))
                         (instantiate-template-term x binds)))
                   (walk (draft lines labels number)
                     (if (null lines)
                         (values draft number)
                         (destructuring-bind (label formula role by) (first lines)
                           (multiple-value-bind (draft number)
                               (draft-line draft (instantiate-template-term formula binds) role
                                           (cons (car by)
                                                 (mapcar (lambda (x) (argument x labels)) (cdr by))))
                             (walk draft (rest lines) (acons label number labels) number))))))
            (walk draft template nil nil))))))

(defun draft-implication (draft stage hyp open-hyps)
  "(VALUES new-draft number): the line for H -> STAGE's formula."
  (if (stage-implication stage)
      (values draft (stage-implication stage))
      (draft-case draft :independent hyp nil nil nil (stage-formula stage) open-hyps
                  (stage-kept stage))))

(defun draft-implications-for (draft stages hyp open-hyps)
  "(VALUES new-draft numbers): DRAFT-IMPLICATION for each of STAGES."
  (if (null stages)
      (values draft nil)
      (multiple-value-bind (draft number) (draft-implication draft (first stages) hyp open-hyps)
        (multiple-value-bind (draft numbers)
            (draft-implications-for draft (rest stages) hyp open-hyps)
          (values draft (cons number numbers))))))

(defun detaching-rule (implication antecedent consequent ledger)
  "The name of the irule that yields CONSEQUENT from IMPLICATION and
ANTECEDENT: MP, whatever the system calls it."
  (let ((e (find-if (lambda (e)
                      (apply-rule e (list implication antecedent) nil consequent ledger nil
                                  (next-fresh-index implication)))
                    (entries-of-kind 'irule ledger))))
    (if e (entry-rule-name e) (fail-expansion :no-detaching-rule))))

(defun implication-citation (line premises e name rules ledger)
  "The lines that take PREMISES to LINE's formula, which LINE derives by
citing E, through E's implication NAME: |- P1 -> (... -> (Pn -> C)), then
one detachment for each Pi."
  (let* ((own (proof-hypotheses (second (entry-payload e))))
         (hyps (loop for premise in premises for i from 0
                     collect (list (list :premise i) premise :hyp nil)))
         ;; A premise that E states twice is discharged once.
         (used (loop for (p . before) on (reverse (mapcar #'list own hyps))
                     unless (member (first p) before :key #'first :test #'equal)
                       collect (second p) into found
                     finally (return (reverse found))))
         (implications (reduce (lambda (hyp rest)
                                 (cons (discharge-formula (line-formula hyp) (first rest) rules) rest))
                               used :from-end t :initial-value (list (line-formula line)))))
    (append hyps
            (list (list (list :detached 0) (first implications) :th
                        (cons name (nth-value 1 (line-references line ledger)))))
            (loop for (implication consequent) on implications
                  for hyp in used for i from 1
                  collect (list (list :detached i) consequent :ir
                                (list (detaching-rule implication (line-formula hyp) consequent ledger)
                                      (list :detached (1- i)) (line-number hyp)))))))

(defun draft-proof (draft lines hyp &key open-hyps premises inlined)
  "(VALUES new-draft last-stage) after processing LINES. When INLINED, LINES
stand for one line of the proof, and their hypotheses are the stages
PREMISES."
  (labels ((walk (draft lines stages open-hyps premises last)
             (if (null lines)
                 (values draft last)
                 (let ((line (first lines)))
                   (if (and inlined (eq (line-role line) :hyp))
                       (next draft lines stages open-hyps (rest premises) (first premises))
                       (multiple-value-bind (draft stage) (add draft line stages open-hyps)
                         (next draft lines stages
                               (if (and (eq (line-role line) :hyp) (stage-kept stage))
                                   (cons (line-formula line) open-hyps)
                                   open-hyps)
                               premises stage))))))
           (next (draft lines stages open-hyps premises stage)
             (walk draft (rest lines) (acons (line-number (first lines)) stage stages)
                   open-hyps premises stage))
           (add (draft line stages open-hyps)
             (destructuring-bind (number formula role by) line
               (declare (ignore number))
               (multiple-value-bind (numbers extras) (line-references line (draft-ledger draft))
                 (let* ((cited (mapcar (lambda (n) (cdr (assoc n stages :test #'equal))) numbers))
                        (premises (mapcar #'stage-formula cited)))
                   (flet ((kept (by)
                            (multiple-value-bind (draft number) (draft-line draft formula role by)
                              (values draft (make-stage formula number nil))))
                          (implied (draft number)
                            (values draft (make-stage formula nil number))))
                     (cond
                       ((and (eq role :hyp) (equal formula hyp))
                        (multiple-value-call #'implied
                          (draft-case draft :assumption hyp nil nil nil formula open-hyps)))
                       ((eq role :hyp) (kept nil))
                       ((every #'stage-kept cited)
                        (kept (cons (car by) (append (mapcar #'stage-kept cited) extras))))
                       ((eq role :ir)
                        (multiple-value-bind (draft premise-lines)
                            (draft-implications-for draft cited hyp open-hyps)
                          (multiple-value-call #'implied
                            (draft-case draft (car by) hyp premises premise-lines extras formula
                                        open-hyps))))
                       (t
                        (multiple-value-bind (draft lines) (detour draft line premises)
                          (draft-proof draft lines hyp :open-hyps open-hyps
                                                       :premises cited :inlined t)))))))))
           (detour (draft line premises)
             ;; (VALUES new-draft lines): LINE by way of an implication.
             (let ((e (or (nth-value 1 (citation-instance line premises (draft-ledger draft) :accepted t))
                          (fail-expansion :no-instance (line-number line)))))
               (multiple-value-bind (name ledger) (add-implication e (draft-rules draft) (draft-ledger draft))
                 (values (make-draft (draft-rules draft) ledger (draft-lines draft) (draft-count draft) (draft-numbers draft))
                         (implication-citation line premises e name (draft-rules draft) ledger))))))
    (walk draft lines nil open-hyps premises nil)))

(defun implication-formula (e rules)
  "(VALUES formula hypotheses): P1 -> (... -> (Pn -> C)) for the derived
entry E: P1, ..., Pn |- C, a repeated premise counted once."
  (let* ((proof (second (entry-payload e)))
         (hyps (remove-duplicates (proof-hypotheses proof) :test #'equal :from-end t)))
    (values (reduce (lambda (hyp formula) (discharge-formula hyp formula rules))
                    hyps :from-end t :initial-value (proof-conclusion proof))
            hyps)))

(defun add-implication (e rules ledger)
  "(VALUES name new-ledger) where theorem NAME, E's with /IMP after it, is
the implication of derived entry E (IMPLICATION-FORMULA). It is made the
first time it is asked for."
  (let* ((law (entry-rule-name e))
         (name (intern (format nil "~A/IMP" (symbol-name law)) (symbol-package law)))
         (known (first (derived-entries name ledger))))
    (multiple-value-bind (formula hyps) (implication-formula e rules)
      (cond
        ((null known)
         (multiple-value-bind (proof ledger)
             (discharge-each (second (entry-payload e)) (reverse hyps) rules ledger law)
           (values name (admit-generated ledger name proof (written-proof e)))))
        ((and (null (proof-hypotheses (second (entry-payload known))))
              (equal (proof-conclusion (second (entry-payload known))) formula))
         (values name ledger))
        (t (fail-expansion :name-taken name))))))

(defun discharge-each (proof hyps rules ledger law)
  "(VALUES proof new-ledger) with each of HYPS discharged from PROOF, that of
the inference law LAW, in turn."
  (if (null hyps)
      (values proof ledger)
      (multiple-value-bind (expanded next) (expand-deduction proof (first hyps) rules ledger)
        (if expanded
            (discharge-each expanded (rest hyps) rules next law)
            (fail-expansion :cited law next)))))

(defun admit-generated (ledger name proof source)
  "LEDGER with theorem NAME, whose kernel-form PROOF was generated, written
like SOURCE (written-form.lisp). The kernel checks it like any other."
  (let* ((written (write-proof proof (note-written-parts nil source ledger) ledger))
         (ledger (check-and-extend ledger 'th name written)))
    (unless (equal (second (entry-payload (first (derived-entries name ledger)))) proof)
      (error "~S was not written as it was generated." name))
    ledger))

(defun finished-proof (draft number ledger)
  "DRAFT's lines as a proof of the formula of line NUMBER: that line last
(its step repeated if others follow it), and no line that is neither a
hypothesis nor used."
  (let* ((lines (draft-lines draft))
         (last (if (= number (draft-count draft))
                   (first lines)
                   (cons (1+ (draft-count draft)) (rest (find number lines :key #'first))))))
    ;; Newest first, so a line's users are seen before it.
    (labels ((walk (lines used kept)
               (if (null lines)
                   kept
                   (let ((line (first lines)))
                     (if (or (eq (line-role line) :hyp) (member (line-number line) used))
                         (walk (rest lines) (union (line-references line ledger) used) (cons line kept))
                         (walk (rest lines) used kept))))))
      (walk (if (eq last (first lines)) lines (cons last lines))
            (list (line-number last)) nil))))

(defun expand-deduction (proof hyp rules ledger)
  "(VALUES expanded new-ledger): an ordinary kernel-form proof of Gamma |-
H -> PHI from kernel-form PROOF of Gamma, HYP |- PHI (already accepted
against LEDGER), and LEDGER with the implications it cites. Or (VALUES NIL
reason) when some step has no case or does not match it."
  (catch 'expand-deduction
    (multiple-value-bind (draft last) (draft-proof (make-draft rules ledger) proof hyp)
      (multiple-value-bind (draft number) (draft-implication draft last hyp nil)
        (values (finished-proof draft number (draft-ledger draft))
                (draft-ledger draft))))))

(defun check-and-extend-by-deduction (ledger rules name hyp-formula raw-proof
                                      &optional (log (silent-log)))
  "LEDGER with theorem NAME: HYP-FORMULA -> PHI, where RAW-PROOF proves PHI
from HYP-FORMULA. RAW-PROOF is expanded by RULES into an ordinary proof,
which the kernel checks. Other hypotheses of RAW-PROOF remain hypotheses of
NAME. The implications (ADD-IMPLICATION) that the proof cites are added
before it."
  (check-admissible-text name (list hyp-formula raw-proof) ledger log)
  (let ((hyp (named->db hyp-formula ledger))
        (proof (named->db raw-proof ledger)))
    (unless (member hyp (proof-hypotheses proof) :test #'equal)
      (refuse-admission log name "~S is not one of its proof's :HYP lines, so nothing ~
                                  would be discharged." hyp-formula))
    (with-verdict-cache ()
      (multiple-value-bind (ok bad) (%check-k-proof proof ledger log)
        (unless ok
          (refuse-admission log name "line ~S of its proof is rejected." bad)))
      (multiple-value-bind (expanded next) (expand-deduction proof hyp rules ledger)
        (unless expanded
          (refuse-admission log name "~S cannot be discharged from its proof ~S."
                            hyp-formula next))
        (unless (and (equal (proof-conclusion expanded)
                            (discharge-formula hyp (proof-conclusion proof) rules))
                     (equal (proof-hypotheses expanded)
                            (remove hyp (proof-hypotheses proof) :test #'equal)))
          (refuse-admission log name "discharging ~S gives a proof of something else."
                            hyp-formula))
        (admit-generated next name expanded (list hyp-formula raw-proof))))))
