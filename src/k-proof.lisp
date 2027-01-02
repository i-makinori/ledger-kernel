;;;; k-proof.lisp -- checking a proof, line by line

(in-package :ledger-kernel)

(defun check-k-proof (raw-proof ledger &optional (log (silent-log)))
  "Check RAW-PROOF, as written, against LEDGER: T, or (VALUES NIL n) where
n is the number of the first rejected line. The proof is first put in
kernel form (NAMED->DB), so bound variables are compared up to renaming. A
line that is not written syntax is rejected (CONTAINS-KERNEL-FORM-P)."
  (let ((bad (find-if #'contains-kernel-form-p raw-proof)))
    (if bad
        (values nil (and (consp bad) (car bad)))
        (with-verdict-cache ()
          (%check-k-proof (named->db raw-proof ledger) ledger log)))))

(defun %check-k-proof (proof ledger &optional (log (silent-log))
                                       (next (next-fresh-index proof)))
  "CHECK-K-PROOF for kernel-form PROOF. LEDGER must already be restricted to
the entries the proof may use. Gamma (the open hypotheses) starts empty and
grows with each :HYP line; the check of a cited entry's proof starts its
own. A proof without lines proves nothing and is rejected, with n = NIL.
%NEXT and above must be fresh for PROOF."
  (labels ((walk (lines proven open-hyps)
             (if (null lines)
                 t
                 (destructuring-bind (line . rest) lines
                   (let ((ok (and (proof-line-p line)
                                  (line-justified-p line proven open-hyps next ledger log))))
                     (log-result log ok "line ~S" (if (consp line) (line-number line) line))
                     (if ok
                         (walk rest
                               (acons (line-number line) (line-formula line) proven)
                               (if (eq (line-role line) :hyp)
                                   (cons (line-formula line) open-hyps)
                                   open-hyps))
                         (values nil (and (consp line) (line-number line)))))))))
    (if proof
        (walk proof nil nil)
        (values nil nil))))

(defun line-justified-p (line proven open-hyps next ledger log)
  "T iff LINE follows from the lines PROVEN (number -> formula) under the
hypotheses OPEN-HYPS. Everything a rule is applied to is locally closed;
that is checked here, once per line, and the matcher relies on it."
  (and (locally-closed-p (line-formula line))
       (locally-closed-p (line-by line))
       (case (line-role line)
         ;; A hypothesis must be a wff, so garbage cannot be assumed.
         (:hyp (%judgement? 'wff? (line-formula line) ledger nil next))
         (:axiom (rule-justifies-p 'axiom line proven open-hyps next ledger))
         (:ir (rule-justifies-p 'irule line proven open-hyps next ledger))
         (:th (let ((premises (cited-formulas (line-references line ledger) proven)))
                (and (listp premises)
                     (citation-instance line premises ledger :log log)
                     t))))))

(defun rule-justifies-p (kind line proven open-hyps next ledger)
  "T iff some axiom or inference rule (KIND) of the name LINE cites yields
its formula (APPLY-RULE)."
  (destructuring-bind (name . args) (line-by line)
    (and (some (lambda (e)
                 (multiple-value-bind (premise-pats extra-pats) (rule-patterns e)
                   (let ((n (length premise-pats)))
                     (and (= (length args) (+ n (length extra-pats)))
                          (let ((premises (cited-formulas (subseq args 0 n) proven)))
                            (and (listp premises)
                                 (apply-rule e premises (nthcdr n args) (line-formula line)
                                             ledger open-hyps next)))))))
               (entries-named name (list kind) ledger))
         t)))
