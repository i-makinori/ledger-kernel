;;;; memoization.lisp -- remembering verdicts on cited proofs

(in-package :ledger-kernel)

;;; Citing an entry E re-verifies its proof under the citation's bindings B,
;;; against the entries before E. The ledger is append-only, so the verdict
;;; depends only on E, B and the vocabulary (which ENTRIES-UPTO leaves
;;; unbounded), and can be remembered. Otherwise nested citations re-verify
;;; the same instances over and over, exponentially often.
;;;
;;; Policy: only entries free of side conditions are memoized: their proofs
;;; use no axiom or rule with a meta-predicate among its conditions
;;; (@not-free-in?, @subst-ok?, ...), and cite only such entries.
;;; Side conditions guard the steps that generalize at once (Gen's "for an
;;; arbitrary x", III.1's instance of a universal), where counting instances
;;; one by one and asserting forall x can part ways -- omega-inconsistency.
;;; No finite check can rule that out, so those steps are never answered
;;; from a cache but unfolded and checked again wherever they are cited.

(defun memoizable-proof-p (proof ledger)
  "T iff PROOF, about to be appended to LEDGER, is free of side conditions."
  (flet ((free-p (e)
           (if (derived-kind-p (entry-kind e))
               (entry-memoizable e)
               (notany #'at-tagged-p (second (entry-payload e))))))
    (every (lambda (line)
             (every #'free-p
                    (entries-named (car (line-by line))
                                   (case (line-role line)
                                     (:hyp nil)
                                     (:axiom '(axiom))
                                     (:ir '(irule))
                                     (t '(th)))
                                   ledger)))
           proof)))

(defun memoized-verdict (e binds ledger check)
  "The verdict of the function CHECK on entry E under BINDS, remembered when E
may be, or everything is. The question holds the last vocabulary entry: that object fixes every
entry before it, hence the vocabulary."
  (if (or (entry-memoizable e) (eq *memoize-citations* :all))
      (remembered (list (entry-k e) binds e (vocabulary-latest (ledger-vocabulary ledger))) check)
      (funcall check)))
