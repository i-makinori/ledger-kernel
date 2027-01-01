;;;; deduction.lisp -- admitting H -> PHI by the Deduction Theorem (TH-DED)

(in-package :ledger-kernel)

;;; The Deduction Theorem is a meta-theorem of a system, not of the
;;; kernel: whether "Gamma, H |- PHI yields Gamma |- H -> PHI" holds
;;; depends on the system's rules (an unrestricted Gen breaks it). So a
;;; .system file must declare it, with one matching rule per way a line
;;; can arise (meta-theorem.lisp), and a system that does not declare it
;;; cannot admit TH-DED entries.
;;;
;;; Checked, for a proof RAW-PROOF of Gamma, H |- PHI:
;;;   1. RAW-PROOF itself, by CHECK-K-PROOF.
;;;   2. DISCHARGEABLE-P: every line is covered by a declared case. A line
;;;      depends on H if it is a :HYP line equal to H, or cites a line that
;;;      does. Then (@vdash H A) must follow by the case for its rule (or
;;;      :ASSUMPTION for H itself) from (@vdash H P) for each cited P. A
;;;      line that does not depend on H must match :INDEPENDENT. A
;;;      derived citation that depends on H needs its cited entry's
;;;      checked instance to be dischargeable, recursively, for each
;;;      premise that depends on H; then Gamma |- H -> PSI follows from the
;;;      Gamma |- H -> Si by propositional steps alone.
;;;
;;; Trusted: the declared cases (each claims the textbook induction step
;;; for its rule goes through in this system), and the final step from
;;; a fully covered proof to Gamma |- H -> PHI. Citations always
;;; re-verify the stored, unexpanded proof (citation.lisp). (A
;;; proof-transforming version is kept in
;;; backup/_backup_deduction-transform.lisp.)

;;; Both the coverage check and the expansion read a proof into STEPS, an
;;; alist from line number to what is known about the line.

(defun dischargeable-p (proof hyp ledger)
  "T iff every line of PROOF (kernel form, already accepted against LEDGER)
is covered by a declared Deduction Theorem case with respect to HYP (see
above). Otherwise (VALUES NIL n), n the first line not covered."
  (labels ((covered-p (case premises extras formula open-hyps)
             (and (apply-deduction-case case hyp premises extras formula ledger open-hyps) t))
           ;; STEPS: number -> (formula . depends-on-hyp-p)
           (walk (lines steps open-hyps)
             (if (null lines)
                 t
                 (let* ((line (first lines))
                        (formula (line-formula line))
                        (role (line-role line))
                        (hyp-p (and (eq role :hyp) (equal formula hyp))))
                   (multiple-value-bind (numbers extras) (line-references line ledger)
                     (let* ((cited (mapcar (lambda (n) (cdr (assoc n steps :test #'equal))) numbers))
                            (premises (mapcar #'car cited))
                            (dependent (or hyp-p (some #'cdr cited))))
                       (if (cond
                             (hyp-p (covered-p :assumption nil nil formula open-hyps))
                             ((not dependent) (covered-p :independent nil nil formula open-hyps))
                             ((eq role :ir)
                              (covered-p (car (line-by line)) premises extras formula open-hyps))
                             (t (citation-dischargeable-p line premises (mapcar #'cdr cited) ledger)))
                           (walk (rest lines)
                                 (acons (line-number line) (cons formula dependent) steps)
                                 (if (and (eq role :hyp) (not hyp-p)) (cons formula open-hyps) open-hyps))
                           (values nil (line-number line)))))))))
    (walk proof nil nil)))

(defun citation-dischargeable-p (line premises dependent ledger)
  "T iff the instance behind the derived citation LINE is dischargeable with
respect to each of PREMISES that depends on the hypothesis (DEPENDENT, a
parallel list of booleans)."
  (multiple-value-bind (instance e) (citation-instance line premises ledger :accepted t)
    (and instance
         (let ((view (entries-upto (entry-k e) ledger)))
           (every (lambda (premise dependent-p)
                    (or (not dependent-p) (dischargeable-p instance premise view)))
                  premises dependent)))))

;;; --- Expansion: the Deduction Theorem as a real proof ---------------------
;;;
;;; With a proof template for every case it needs (meta-theorem.lisp), a
;;; proof of Gamma, H |- PHI is turned into an ordinary proof of
;;; Gamma |- H -> PHI, line by line, the textbook way:
;;;   - a line that does not depend on H is kept as it is, and, when a later
;;;     step needs H -> A, the :INDEPENDENT template derives it;
;;;   - H itself becomes the :ASSUMPTION template's H -> H;
;;;   - a line made by an irule from lines that depend on H becomes that
;;;     irule's template, from the H -> P of its premises;
;;;   - a theorem cited from lines that depend on H is unfolded: the lines of
;;;     its instance (a TH-DED's expanded first, recursively) are processed
;;;     in its place, its hypotheses being the cited steps.
;;; The result is checked by %CHECK-K-PROOF like any proof, so nothing in
;;; this section is trusted.
;;;
;;; The expansion is a fold over the lines. Its accumulator is an immutable
;;; DRAFT, and what is known about each source line is a STAGE.

(defstruct (draft (:constructor make-draft (&optional lines (count 0) implications)))
  "LINES written so far, newest first, numbered 1..COUNT. IMPLICATIONS maps
the number of a kept line A to that of H -> A, once derived."
  (lines nil :read-only t) (count 0 :read-only t) (implications nil :read-only t))

(defstruct (stage (:constructor make-stage (formula kept implication)))
  "A source line: its FORMULA, and the draft's line for the formula itself
(KEPT, if it does not depend on H) or for H -> FORMULA (IMPLICATION)."
  (formula nil :read-only t) (kept nil :read-only t) (implication nil :read-only t))

(defun fail-expansion (&rest reason)
  (throw 'expand-deduction (values nil reason)))

(defun draft-line (draft formula role by)
  "(VALUES new-draft number) with one more line."
  (let ((number (1+ (draft-count draft))))
    (values (make-draft (cons (list number formula role by) (draft-lines draft))
                        number (draft-implications draft))
            number)))

(defun template-reference (x premises line)
  "The draft line a template's argument X names: :PREMISE-i or :LINE."
  (let ((i (and (keywordp x) (symbol-number x "PREMISE-"))))
    (cond (i (nth i premises))
          ((eq x :line) line))))

(defun draft-case (draft case hyp premises premise-lines extras formula ledger open-hyps &optional line)
  "(VALUES new-draft number-of-H->FORMULA): write out the template of CASE.
PREMISE-LINES are the draft's lines for H -> each premise, LINE the one for
FORMULA itself (for :INDEPENDENT)."
  (multiple-value-bind (binds template)
      (apply-deduction-case case hyp premises extras formula ledger open-hyps)
    (unless binds (fail-expansion :no-case case))
    (unless template (fail-expansion :no-template case))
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
                                     (if (consp by)
                                         (cons (car by) (mapcar (lambda (x) (argument x labels)) (cdr by)))
                                         by))
                       (walk draft (rest lines) (acons label number labels) number))))))
      (walk draft template nil nil))))

(defun draft-implication (draft step hyp ledger open-hyps)
  "(VALUES new-draft number): the line for H -> STEP's formula, derived by
the :INDEPENDENT case the first time a kept line needs it."
  (let* ((kept (stage-kept step))
         (known (or (stage-implication step) (treap-find (draft-implications draft) kept))))
    (if known
        (values draft known)
        (multiple-value-bind (draft number)
            (draft-case draft :independent hyp nil nil nil (stage-formula step) ledger open-hyps kept)
          (values (make-draft (draft-lines draft) (draft-count draft)
                              (treap-insert (draft-implications draft) kept number))
                  number)))))

(defun draft-implications-for (draft steps hyp ledger open-hyps)
  "(VALUES new-draft numbers): DRAFT-IMPLICATION for each of STEPS."
  (if (null steps)
      (values draft nil)
      (multiple-value-bind (draft number) (draft-implication draft (first steps) hyp ledger open-hyps)
        (multiple-value-bind (draft numbers)
            (draft-implications-for draft (rest steps) hyp ledger open-hyps)
          (values draft (cons number numbers))))))

(defun unfolded-lines (line premises ledger)
  "The proof behind the derived citation LINE, a TH-DED's expanded."
  (multiple-value-bind (instance e instance-hyp)
      (citation-instance line premises ledger :accepted t)
    (unless instance (fail-expansion :no-instance (line-number line)))
    (if (eq (entry-kind e) 'th-ded)
        (multiple-value-bind (proof why)
            (expand-deduction instance instance-hyp (entries-upto (entry-k e) ledger))
          (or proof (fail-expansion :cited (entry-rule-name e) why)))
        instance)))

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
                        (draft-proof draft (unfolded-lines line premises ledger) hyp ledger
                                     :open-hyps open-hyps :premises cited :inlined t)))))))))
    (walk draft lines nil open-hyps premises nil)))

(defun expand-deduction (proof hyp ledger)
  "An ordinary kernel-form proof of Gamma |- H -> PHI from kernel-form PROOF
of Gamma, HYP |- PHI (already accepted against LEDGER), or (VALUES NIL
reason) when some step has no template or cannot be unfolded."
  (catch 'expand-deduction
    (multiple-value-bind (draft last) (draft-proof (make-draft) proof hyp ledger)
      (multiple-value-bind (draft number) (draft-implication draft last hyp ledger nil)
        ;; The last line's H -> PHI must be the last line of the result.
        (unless (= number (draft-count draft))
          (fail-expansion :conclusion-not-last))
        (reverse (draft-lines draft))))))

(defun expanded-deduction-checks-p (raw-proof hyp ledger)
  "T iff RAW-PROOF (kernel form, Gamma, HYP |- PHI) expands
(EXPAND-DEDUCTION) into a proof that CHECK-K-PROOF accepts against LEDGER,
whose hypotheses are Gamma and whose conclusion is HYP -> PHI as the
system writes it. Otherwise (VALUES NIL reason)."
  (multiple-value-bind (expanded why) (expand-deduction raw-proof hyp ledger)
    (cond
      ((null expanded) (values nil why))
      ((not (equal (proof-conclusion expanded)
                   (discharge-formula hyp (proof-conclusion raw-proof) ledger)))
       (values nil :wrong-conclusion))
      ((not (equal (proof-hypotheses expanded)
                   (remove hyp (proof-hypotheses raw-proof) :test #'equal)))
       (values nil :wrong-hypotheses))
      (t (multiple-value-bind (ok bad) (%check-k-proof expanded ledger)
           (if ok t (values nil (list :rejected-line bad))))))))

(defun check-and-extend-by-deduction-direct (ledger name hyp-formula raw-proof
                                             &optional (log (silent-log)))
  "Admit HYP-FORMULA -> PHI (as the system's :DISCHARGE declaration writes
it), PHI being RAW-PROOF's conclusion, as TH-DED entry NAME. Requires the
system to declare the Deduction Theorem and RAW-PROOF to be covered by its
cases (DISCHARGEABLE-P). Other hypotheses of RAW-PROOF must be supplied
when the entry is cited. Returns the new ledger."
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
      (multiple-value-bind (ok bad) (dischargeable-p proof hyp ledger)
        (unless ok
          (refuse-admission log name "line ~S is not covered by any Deduction Theorem case ~
                                      of this system, so ~S cannot be discharged."
                            bad hyp-formula)))
      ;; With a template for every case it uses, the discharge is also built
      ;; as a real proof and checked; otherwise the declared cases are
      ;; trusted for this entry. The ORIGIN records which (:EXPANDED).
      (multiple-value-bind (expanded why) (expanded-deduction-checks-p proof hyp ledger)
        (log-result log t "admission of ~S" name)
        (ledger-append ledger 'th-ded (list name hyp proof)
                       (list :derived-by-deduction hyp-formula raw-proof
                             :expanded (and expanded t)
                             :not-expanded-because (and (not expanded) why)))))))

(defun deduction-entry-expanded-p (e)
  "T iff TH-DED entry E was admitted with its discharge built as a real,
checked proof (EXPANDED-DEDUCTION-CHECKS-P)."
  (getf (cdddr (entry-origin e)) :expanded))

(defun expand-deduction-entry (e ledger)
  "The real proof of Gamma |- H -> PHI behind TH-DED entry E of LEDGER, in
kernel form, or (VALUES NIL reason)."
  (destructuring-bind (name hyp proof) (entry-payload e)
    (declare (ignore name))
    (expand-deduction proof hyp (entries-upto (entry-k e) ledger))))
