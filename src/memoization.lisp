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
;;; (@not-free-in?, @subst-ok?, ...), cite only such entries, and, for a
;;; TH-DED, are discharged through Deduction Theorem cases without one.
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

(defun memoizable-scope (kind payload ledger)
  "How far the entry (KIND PAYLOAD), about to be appended to LEDGER, is free
of side conditions: :DISCHARGE if also when the Deduction Theorem is applied
through its proof, :PROOF if only as a proof, NIL if it is not."
  (labels ((named-free-p (name kind)
             (notany (lambda (e) (some #'at-tagged-p (second (entry-payload e))))
                     (entries-named name (list kind) ledger)))
           (cases-free-p (&rest names)
             (every (lambda (name) (named-free-p name 'deduction-case)) names))
           (line-free-p (line discharging)
             (let ((name (car (line-by line))))
               (case (line-role line)
                 (:hyp (or (not discharging) (cases-free-p :assumption :independent)))
                 (:axiom (and (named-free-p name 'axiom)
                              (or (not discharging) (cases-free-p :independent))))
                 (:ir (and (named-free-p name 'irule)
                           (or (not discharging) (cases-free-p name :independent))))
                 ((:th :th-ded)
                  (every (lambda (e)
                           (if discharging
                               (eq (entry-memoizable e) :discharge)
                               (entry-memoizable e)))
                         (derived-entries name ledger))))))
           (proof-free-p (proof discharging)
             (every (lambda (line) (line-free-p line discharging)) proof)))
    (let ((proof (car (last payload))))
      (cond ((proof-free-p proof t) :discharge)
            ((and (eq kind 'th) (proof-free-p proof nil)) :proof)))))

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
