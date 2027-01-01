;;;; citation.lisp -- citing a theorem: the instance of its proof

(in-package :ledger-kernel)

;;; A line citing derived entry E is never trusted on a pattern match:
;;;   1. RENAME      apply the citation's :INST variable renaming to E's
;;;                  stored proof.
;;;   2. MATCH       find schema bindings by matching E's premises against
;;;                  the cited formulas and its conclusion against the line,
;;;                  seeded with :INST's explicit bindings.
;;;   3. INSTANTIATE apply them to the stored proof.
;;;   4. COMPARE     its premises and conclusion must EQUAL the cited
;;;                  formulas and the line's formula.
;;;   5. RE-VERIFY   check the instantiated proof against the entries
;;;                  before E.
;;; Soundness rests on steps 4-5 only; a bug in 1-3 can reject a good
;;; citation, never accept a bad one.
;;;
;;; A TH-DED entry (NAME H PROOF) yields H -> PHI, written as the system's
;;; :DISCHARGE declaration says (meta-theorem.lisp). Only H is discharged:
;;; PROOF's other hypotheses remain premises to be cited.
;;;
;;; :INST syntax, e.g. (th-foo 3 4 :inst ((A (.eq v0 v1))
;;;                                       (P (v2) (.in v2 v1))
;;;                                       (v0 v7))):
;;;   (A formula)          atomic-wff symbol A := formula
;;;   (P (x1..xn) body)    predicate schema P := lambda
;;;   (v0 t)               rename variable v0 to term t everywhere; if v0 is
;;;                        ever generalized, t must be a variable
;;; Needed when matching cannot find a binding, and for renaming, which
;;; matching never does.

(defun parse-inst-item (item ledger)
  "(VALUES binding renaming-p) for one ITEM of an :INST list, or NIL."
  (and (proper-list-p item) (consp item) (symbolp (car item))
       (destructuring-bind (sym . values) item
         (let ((n (length values)) (arity (predicate-schema-arity sym ledger)))
           (cond
             ((and (= n 1) (atomic-wff-symbol-p sym ledger)) (cons sym (first values)))
             ((and (= n 1) (variable-p sym ledger)) (values (cons sym (first values)) t))
             ((and arity (= n 2) (proper-list-p (first values))
                   (= (length (first values)) arity)
                   (distinct-variables-p (first values) ledger))
              (cons sym (cons :lambda values))))))))

(defun parse-citation-inst (inst ledger)
  "(VALUES RENAMING SCHEMA-BINDS OK) for an :INST list: RENAMING an alist
variable -> term, SCHEMA-BINDS bindings for MATCH-SCHEMA-ATOMS."
  (let ((renaming nil) (binds nil))
    (dolist (item inst (values (nreverse renaming) (nreverse binds) t))
      (multiple-value-bind (binding renaming-p) (parse-inst-item item ledger)
        (cond ((null binding) (return (values nil nil nil)))
              (renaming-p (push binding renaming))
              (t (push binding binds)))))))

(defun derived-entry-proof (e)
  "(VALUES proof hyp): the stored proof of TH / TH-DED entry E, and the
hypothesis a TH-DED discharges."
  (if (eq (entry-kind e) 'th-ded)
      (values (third (entry-payload e)) (second (entry-payload e)))
      (second (entry-payload e))))

(defun derived-statement (e proof hyp ledger)
  "(VALUES premises conclusion) of E read off PROOF and HYP, an instance of
its stored ones. CONCLUSION is NIL if the system cannot write H -> PHI."
  (if (eq (entry-kind e) 'th-ded)
      (values (remove hyp (proof-hypotheses proof) :test #'equal)
              (discharge-formula hyp (proof-conclusion proof) ledger))
      (values (proof-hypotheses proof) (proof-conclusion proof))))

(defun propose-instance (e premises conclusion inst ledger)
  "Steps 1-4 for entry E cited from PREMISES for CONCLUSION: (VALUES
instantiated-proof instantiated-hyp bindings), or NIL. The bindings'
next fresh variable is fresh for the instance. LEDGER is used
exactly as received; widening it would let a proof reach later entries."
  (multiple-value-bind (renaming seed ok) (parse-citation-inst inst ledger)
    (when ok
      (multiple-value-bind (stored stored-hyp) (derived-entry-proof e)
        (let ((proof (instantiate-proof stored renaming))
              (hyp (instantiate-schema-atoms stored-hyp renaming)))
          (multiple-value-bind (own-premises own-conclusion) (derived-statement e proof hyp ledger)
            (when (and own-conclusion (= (length own-premises) (length premises)))
              (let* ((next (next-fresh-index seed proof premises conclusion))
                     (binds (match-schemas (append own-premises (list own-conclusion))
                                           (append premises (list conclusion))
                                           ledger
                                           (acons :next-fresh next seed))))
                (unless (match-fail-p binds)
                  (let ((instance (instantiate-proof proof binds))
                        (instance-hyp (instantiate-schema-atoms hyp binds)))
                    (when (and (equal (mapcar (lambda (p) (instantiate-schema-atoms p binds)) own-premises)
                                      premises)
                               (equal (nth-value 1 (derived-statement e instance instance-hyp ledger))
                                      conclusion)
                               (every (lambda (h)
                                        (or (member h premises :test #'equal)
                                            (and (eq (entry-kind e) 'th-ded) (equal h instance-hyp))))
                                      (proof-hypotheses instance)))
                      (values instance instance-hyp (cons renaming binds)))))))))))))

(defun citation-instance (line premises ledger &key (log (silent-log)) accepted)
  "The first entry that justifies the derived citation LINE, given the
formulas PREMISES of the lines it cites: (VALUES instance entry
instance-hyp), or NIL. ACCEPTED says LINE has already been accepted: if
only one entry has the name, its instance needs no second verification."
  (destructuring-bind (name . args) (line-by line)
    (multiple-value-bind (numbers inst ok) (split-citation-inst args)
      (declare (ignore numbers))
      (when ok
        (let* ((entries (derived-entries name ledger))
               (known (and accepted (null (rest entries)))))
          (dolist (e entries)
            (multiple-value-bind (instance hyp binds)
                (propose-instance e premises (line-formula line) inst ledger)
              (when (and instance
                         (or known
                             (memoized-verdict
                              e binds ledger
                              (lambda ()
                                (values (%check-k-proof instance (entries-upto (entry-k e) ledger)
                                                        log (next-fresh binds)))))))
                (return (values instance e hyp))))))))))
