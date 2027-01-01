;;;; display.lisp -- what an entry says, as the web UI shows it

(in-package :ledger-kernel)

;;; Every entry is shown with its bound variables named ?BV1, ?BV2, ...
;;; (displayed ?bV₁, ?bV₂, ...): a theorem's, which the kernel stores
;;; nameless (de Bruijn), numbered per formula in order of appearance; a
;;; rule's, as registered (system-spec.lisp). Free variables, atoms and
;;; the rule's other pattern variables keep their names.

;;; Entries are shown as written, not as the kernel stores them: the
;;; payload has every abbreviation expanded into primitive symbols. The
;;; written text, kept in the ORIGIN, is put in kernel form without expansion
;;; so that its bound variables can be named ?BVn too.

(defun schematic-kind-p (kind)
  "Kinds whose payload is (NAME CONDITIONS FORM)."
  (member kind '(axiom irule deduction-case wff? term? var?) :test #'eq))

(defun entry-name (e)
  (let ((payload (entry-payload e)))
    (cond ((atom payload) payload)
          ((eq (entry-kind e) 'abbreviation) (car (first payload))) ; the head
          (t (first payload)))))

(defun written-derivation (e ledger)
  "(VALUES proof discharged-hypothesis) of TH / TH-DED entry E as written."
  (destructuring-bind (name . parts) (entry-source-payload e)
    (declare (ignore name))
    (let ((parts (mapcar (lambda (x) (named->db x ledger :expand nil)) parts)))
      (values (car (last parts)) (and (rest parts) (first parts))))))

(defun written-rule (e)
  "(CONDITIONS FORM) of rule-like entry E as written, with its bound
pattern variables named as registered (?BVn)."
  (let* ((origin (cdr (entry-origin e)))
         (written (getf origin :written)))
    (if written
        (sublis (getf origin :source-names) written)
        (cdr (entry-payload e)))))

(defun display-pattern (x payload)
  "A rule pattern X for display: a binder over a concrete variable is named
?BVn too, numbered after the rule's own ?BVn names in PAYLOAD."
  (db->bv-named (pattern->db x) (max 1 (next-number "?BV" payload))))

(defun entry-proof (e ledger)
  "The proof of a derived entry, for display, or NIL."
  (when (derived-kind-p (entry-kind e))
    (let ((proof (written-derivation e ledger)))
      (flet ((show-argument (x) (if (assoc x proof :test #'equal) x (db->bv-named x))))
        (loop for (number formula role by) in proof
              collect (list number (db->bv-named formula) role
                            (if (consp by) (cons (car by) (mapcar #'show-argument (cdr by))) by)))))))

(defun entry-discharged (e ledger)
  "The hypothesis a TH-DED entry discharges, for display."
  (db->bv-named (nth-value 1 (written-derivation e ledger))))

(defun entry-statement (e ledger)
  "(VALUES PREMISES CONCLUSION) -- what the entry asserts. PREMISES are the
formulas it needs cited; CONCLUSION is what it yields. Axiom and rule
schemas contain ?-pattern variables."
  (let* ((kind (entry-kind e))
         (payload (entry-payload e))
         (form (and (schematic-kind-p kind) (second (written-rule e)))))
    (flet ((pattern (x) (display-pattern x payload)))
      (case kind
        ((th th-ded)
         (multiple-value-bind (proof hyp) (written-derivation e ledger)
           (let ((premises (proof-hypotheses proof)) (conclusion (proof-conclusion proof)))
             (when (eq kind 'th-ded)
               (setf premises (remove hyp premises :test #'equal)
                     conclusion (discharge-formula hyp conclusion ledger)))
             (values (mapcar #'db->bv-named premises) (db->bv-named conclusion)))))
        ;; An abbreviation reads as HEAD := BODY, as written.
        (abbreviation
         (destructuring-bind (head body) (or (getf (cdr (entry-origin e)) :written) payload)
           (values (list head) body)))
        ;; The discharge declaration reads as (@vdash ?H ?A) => its formula.
        (deduction-discharge (values (list (first payload)) (second payload)))
        (axiom (values nil (pattern (second form))))
        ((irule deduction-case)
         (values (mapcar #'pattern (first form)) (pattern (car (last form)))))
        ((wff? term? var?) (values nil (pattern form)))
        (predicate-schema-symbol
         (values nil (cons (first payload)
                           (loop for i from 1 to (second payload)
                                 collect (intern (format nil "?X~D" i) :ledger-kernel)))))
        (t (values nil payload))))))

(defun entry-conditions (e)
  "Side conditions of an axiom / rule / formation schema, as written."
  (and (schematic-kind-p (entry-kind e)) (first (written-rule e))))

(defun definition-entry-p (e)
  "T for the theorem NAME-DEF that DEFINE-FUNCTION-BY-DESCRIPTION proves."
  (let ((origin (entry-origin e)))
    (and (eq (first origin) :derived) (eq (third origin) :by-description))))

(defun auxiliary-name-p (name)
  "Entries generated as intermediate steps (PROVE-TAUTOLOGY's NAME.T1,
NAME.CONTRA, ...; NAME-S1, NAME-STEP2, ...; induction pieces NAME-BASE,
NAME-STEP, NAME-IND)."
  (and (symbolp name)
       (let ((s (symbol-name name)))
         (or (find #\. s :start 1)
             (search "-STEP" s)
             (let ((n (length s)))       ; induction pieces NAME-BASE / NAME-IND
               (or (and (> n 5) (string= (subseq s (- n 5)) "-BASE"))
                   (and (> n 4) (string= (subseq s (- n 4)) "-IND"))))
             (let ((pos (search "-S" s :from-end t)))
               (and pos (< (+ pos 2) (length s))
                    (every #'digit-char-p (subseq s (+ pos 2)))))))))

(defun entry-aux-p (e)
  "An intermediate lemma of some other proof (see AUXILIARY-NAME-P), or the
implication of an inference law, which nobody wrote."
  (and (derived-kind-p (entry-kind e))
       (or (auxiliary-name-p (entry-name e)) (implication-entry-p e))))

(defun find-cited-entry (line ledger)
  "The entry that the justification of proof LINE refers to, or NIL."
  (destructuring-bind (role by) (cddr line)
    (and (consp by)
         (first (entries-named (car by)
                               (case role
                                 (:axiom '(axiom))
                                 (:ir '(irule))
                                 ((:th :th-ded) '(th th-ded)))
                               ledger)))))
