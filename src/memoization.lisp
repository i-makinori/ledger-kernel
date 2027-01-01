;;;; memoization.lisp -- remembering verdicts on cited proofs

(in-package :ledger-kernel)

;;; Citing an entry E re-verifies its proof under the citation's bindings B,
;;; against the entries before E. The ledger is append-only, so the verdict
;;; depends only on E, B and the vocabulary (which ENTRIES-UPTO leaves
;;; unbounded), and can be remembered. Otherwise nested citations re-verify
;;; the same instances over and over, exponentially often.
;;;
;;; A cache lives only as long as one check or one load (WITH-VERDICT-CACHE):
;;; nothing is remembered between them, and threads never share one.
;;;
;;; Policy: only entries free of side conditions are memoized: their proofs
;;; use no axiom or rule with a meta-predicate among its conditions
;;; (@not-free-in?, @subst-ok?, ...), and cite only such entries.
;;; Side conditions guard the steps that generalize at once (Gen's "for an
;;; arbitrary x", III.1's instance of a universal), where counting instances
;;; one by one and asserting forall x can part ways -- omega-inconsistency.
;;; No finite check can rule that out, so those steps are never answered
;;; from a cache but unfolded and checked again wherever they are cited.

(defparameter *memoize-citations* t
  "NIL makes every check and load re-verify every citation in full.")

(defvar *verdicts* nil
  "The cache in use, bound by WITH-VERDICT-CACHE; NIL outside of it.")

(defmacro with-verdict-cache (() &body body)
  "Run BODY with a verdict cache: the one already in use, or a new one that
ends with BODY."
  `(let ((*verdicts* (or *verdicts*
                         (and *memoize-citations* (make-hash-table :test #'equal)))))
     ,@body))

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
                                     (t '(th th-ded)))
                                   ledger)))
           proof)))

(defun memoized-verdict (e binds ledger check)
  "The verdict of the function CHECK on entry E under BINDS, from the cache
when E may be memoized and it is there. The key holds the last vocabulary
entry: that object fixes every entry before it, hence the vocabulary."
  (if (and *verdicts* (entry-memoizable e))
      (let ((key (list (entry-k e) binds e (vocabulary-latest (ledger-vocabulary ledger)))))
        (multiple-value-bind (verdict found) (gethash key *verdicts*)
          (if found
              verdict
              (setf (gethash key *verdicts*) (funcall check)))))
      (funcall check)))
