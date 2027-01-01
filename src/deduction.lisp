;;;; deduction.lisp -- the Deduction Theorem as an abbreviation (TH-DED)

(in-package :ledger-kernel)

;;; A proof of Gamma, H |- PHI abbreviates one of Gamma |- H -> PHI. Here
;;; the second is written out, line by line, the textbook way:
;;;   - a line that does not depend on H is kept as it is, and, when a later
;;;     step needs H -> A, the :INDEPENDENT template derives it;
;;;   - H itself becomes the :ASSUMPTION template's H -> H;
;;;   - a line made by an irule from lines that depend on H becomes that
;;;     irule's template, from the H -> P of its premises;
;;;   - a theorem cited from lines that depend on H is unfolded: the lines of
;;;     its instance are processed in its place, its hypotheses being the
;;;     cited steps.
;;; The templates come from the .system file (meta-theorem.lisp); an irule
;;; without one cannot be used on a line that depends on H.
;;;
;;; A formula is derived once however often it is needed, and steps that the
;;; conclusion does not use are left out.
;;;
;;; The result is what gets checked, stored and re-verified at citations. So
;;; nothing in this file is trusted, nor is the Deduction Theorem.
;;;
;;; The expansion is a fold over the lines. Its accumulator is an immutable
;;; DRAFT, and what is known about each source line is a STAGE.

(defstruct (draft (:constructor make-draft (&optional lines (count 0) numbers)))
  "LINES written so far, newest first, numbered 1..COUNT. NUMBERS maps each
formula derived to its line, so that none is derived twice."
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
        (values (make-draft (cons (list number formula role by) (draft-lines draft))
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

(defun draft-case (draft case hyp premises premise-lines extras formula ledger open-hyps &optional line)
  "(VALUES new-draft number-of-H->FORMULA): unless it is already there, write
out the template of CASE. PREMISE-LINES are the draft's lines for H -> each
premise, LINE the one for FORMULA itself (for :INDEPENDENT)."
  (let ((known (tree-get (draft-numbers draft) (discharge-formula hyp formula ledger))))
    (if known
        (values draft known)
        (multiple-value-bind (binds template)
            (apply-deduction-case case hyp premises extras formula ledger open-hyps)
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

(defun draft-implication (draft stage hyp ledger open-hyps)
  "(VALUES new-draft number): the line for H -> STAGE's formula."
  (if (stage-implication stage)
      (values draft (stage-implication stage))
      (draft-case draft :independent hyp nil nil nil (stage-formula stage) ledger open-hyps
                  (stage-kept stage))))

(defun draft-implications-for (draft steps hyp ledger open-hyps)
  "(VALUES new-draft numbers): DRAFT-IMPLICATION for each of STEPS."
  (if (null steps)
      (values draft nil)
      (multiple-value-bind (draft number) (draft-implication draft (first steps) hyp ledger open-hyps)
        (multiple-value-bind (draft numbers)
            (draft-implications-for draft (rest steps) hyp ledger open-hyps)
          (values draft (cons number numbers))))))

(defun rename-inner-variables (proof avoid ledger)
  "PROOF with each variable that occurs in AVOID but in neither PROOF's
hypotheses nor its conclusion replaced by a fresh one. Such a variable is
the cited proof's own affair, and its name must not clash with the
hypotheses of the proof it is written into: Gen over v0 is refused while a
hypothesis about v0 is open."
  (let* ((statement (cons (proof-conclusion proof) (proof-hypotheses proof)))
         (clashing (remove-if (lambda (v) (occurs-symbol-p v statement))
                              (intersection (free-vars (mapcar #'rest proof) ledger)
                                            (free-vars avoid ledger)))))
    (instantiate-proof proof
                       (loop for v in clashing
                             for n from (next-fresh-index proof avoid)
                             collect (cons v (fresh-var n))))))

(defun unfolded-lines (line premises avoid ledger)
  "The instance behind the derived citation LINE, ready to be written in its
place where the formulas AVOID are in play."
  (rename-inner-variables (or (citation-instance line premises ledger :accepted t)
                              (fail-expansion :no-instance (line-number line)))
                          avoid ledger))

(defun draft-proof (draft lines hyp ledger &key open-hyps premises inlined)
  "(VALUES new-draft last-step) after processing LINES. When INLINED, LINES
are a cited theorem's, and their hypotheses are the steps PREMISES."
  (labels ((walk (draft lines steps open-hyps premises last)
             (if (null lines)
                 (values draft last)
                 (let ((line (first lines)))
                   (if (and inlined (eq (line-role line) :hyp))
                       (next draft lines steps open-hyps (rest premises)
                             (or (first premises) (fail-expansion :premise-count)))
                       (multiple-value-bind (draft step) (add draft line steps open-hyps)
                         (next draft lines steps
                               (if (and (eq (line-role line) :hyp) (stage-kept step))
                                   (cons (line-formula line) open-hyps)
                                   open-hyps)
                               premises step))))))
           (next (draft lines steps open-hyps premises step)
             (walk draft (rest lines) (acons (line-number (first lines)) step steps)
                   open-hyps premises step))
           (add (draft line steps open-hyps)
             (destructuring-bind (number formula role by) line
               (declare (ignore number))
               (multiple-value-bind (numbers extras) (line-references line ledger)
                 (let* ((cited (mapcar (lambda (n) (cdr (assoc n steps :test #'equal))) numbers))
                        (premises (mapcar #'stage-formula cited)))
                   (flet ((kept (by)
                            (multiple-value-bind (draft number) (draft-line draft formula role by)
                              (values draft (make-stage formula number nil))))
                          (implied (draft number)
                            (values draft (make-stage formula nil number))))
                     (cond
                       ((and (eq role :hyp) (equal formula hyp))
                        (multiple-value-call #'implied
                          (draft-case draft :assumption hyp nil nil nil formula ledger open-hyps)))
                       ((eq role :hyp) (kept nil))
                       ((every #'stage-kept cited)
                        (kept (cons (car by) (append (mapcar #'stage-kept cited) extras))))
                       ((eq role :ir)
                        (multiple-value-bind (draft premise-lines)
                            (draft-implications-for draft cited hyp ledger open-hyps)
                          (multiple-value-call #'implied
                            (draft-case draft (car by) hyp premises premise-lines extras formula
                                        ledger open-hyps))))
                       (t
                        (draft-proof draft (unfolded-lines line premises (cons hyp open-hyps) ledger)
                                     hyp ledger
                                     :open-hyps open-hyps :premises cited :inlined t)))))))))
    (walk draft lines nil open-hyps premises nil)))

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

(defun expand-deduction (proof hyp ledger)
  "An ordinary kernel-form proof of Gamma |- H -> PHI from kernel-form PROOF
of Gamma, HYP |- PHI (already accepted against LEDGER), or (VALUES NIL
reason) when some step has no case or does not match it."
  (catch 'expand-deduction
    (multiple-value-bind (draft last) (draft-proof (make-draft) proof hyp ledger)
      (multiple-value-bind (draft number) (draft-implication draft last hyp ledger nil)
        (finished-proof draft number ledger)))))

(defun check-and-extend-by-deduction-direct (ledger name hyp-formula raw-proof
                                             &optional (log (silent-log)))
  "Admit HYP-FORMULA -> PHI (as the system's :DISCHARGE declaration writes
it), PHI being RAW-PROOF's conclusion, as TH-DED entry NAME: expand
RAW-PROOF into an ordinary proof of it and check that. Other hypotheses of
RAW-PROOF must be supplied when the entry is cited. The entry holds the
expansion; its ORIGIN keeps what was written. Returns the new ledger."
  (check-admissible-text name (list hyp-formula raw-proof) ledger log)
  (unless (deduction-discharge-entry ledger)
    (refuse-admission log name "this system does not declare the Deduction Theorem ~
                                (:meta-theorem deduction ...)."))
  (let ((hyp (named->db hyp-formula ledger))
        (proof (named->db raw-proof ledger)))
    (unless (member hyp (proof-hypotheses proof) :test #'equal)
      (refuse-admission log name "~S is not one of its proof's :HYP lines, so nothing ~
                                  would be discharged." hyp-formula))
    (with-verdict-cache ()
      (multiple-value-bind (ok bad) (%check-k-proof proof ledger log)
        (unless ok
          (refuse-admission log name "line ~S of its proof is rejected." bad)))
      (multiple-value-bind (expanded why) (expand-deduction proof hyp ledger)
        (unless expanded
          (refuse-admission log name "~S cannot be discharged from its proof ~S."
                            hyp-formula why))
        (multiple-value-bind (ok bad) (%check-k-proof expanded ledger)
          (unless ok
            (refuse-admission log name "discharging ~S gives a proof rejected at ~S."
                              hyp-formula (find bad expanded :key #'first))))
        (unless (and (equal (proof-conclusion expanded)
                            (discharge-formula hyp (proof-conclusion proof) ledger))
                     (equal (proof-hypotheses expanded)
                            (remove hyp (proof-hypotheses proof) :test #'equal)))
          (refuse-admission log name "discharging ~S gives a proof of something else."
                            hyp-formula))
        (log-result log t "admission of ~S" name)
        (ledger-append ledger 'th-ded (list name expanded)
                       (list :derived-by-deduction hyp-formula raw-proof))))))
