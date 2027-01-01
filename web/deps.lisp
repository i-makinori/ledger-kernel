;;;; deps.lisp -- who uses what: citation graph, foundations, dependents
;;;;
;;;; Built once per world from the stored proofs (read-only, outside the
;;;; trusted kernel):
;;;;
;;;;   CITES      k -> entries k's stored proof cites directly (axioms,
;;;;              inference rules, derived entries). A function defined by
;;;;              description counts as citing its existence and uniqueness
;;;;              theorems: that is what justifies its defining axiom.
;;;;   CITED-BY   the reverse.
;;;;
;;;; From these:
;;;;   FOUNDATIONS   the axioms, inference rules and definitions an entry
;;;;                 ultimately rests on (transitively through derived
;;;;                 entries), and whether any step on the way was admitted
;;;;                 by trusting the Deduction Theorem as a meta-theorem
;;;;                 (a TH-DED entry).
;;;;   USED-BY       the entries that cite it -- an auxiliary entry (an
;;;;                 intermediate lemma such as NAME.T5 or NAME-S1) is
;;;;                 replaced by whatever uses IT, so counts are not inflated
;;;;                 by the internal steps of one proof.
;;;;   DEPENDENTS    every non-auxiliary derived entry that depends on it,
;;;;                 directly or not.

(in-package :ledger-kernel)

(defstruct deps
  "Hash tables keyed by entry number, filled by BUILD-DEPS and only read
afterwards."
  (cites nil :read-only t)        ; k -> list of k
  (cited-by nil :read-only t)     ; k -> list of k
  (foundations nil :read-only t)  ; k -> (ks . deduction-trusted-p)
  (ledger nil :read-only t))

(defun direct-citations (e ledger)
  "The numbers of the entries that E's proof, or a definition, cites."
  (remove-duplicates
   (mapcar #'entry-k
           (append (remove nil (mapcar (lambda (line) (find-cited-entry line ledger))
                                       (entry-proof e ledger)))
                   ;; (:define-function-by-description ... existence uniqueness)
                   (loop for name in (last (by-description-command e) 2)
                         append (derived-entries name ledger))))
   :from-end t))

(defun own-foundations (e cites foundations)
  "(KS . DEDUCTION-TRUSTED-P) for E, given those of the earlier entries."
  (let ((k (entry-k e)) (kind (entry-kind e)))
    (cond
      ((member kind '(axiom irule)) (list (list k)))
      ((derived-kind-p kind)
       (let ((below (mapcar (lambda (c) (gethash c foundations)) cites)))
         (cons (reduce #'union (mapcar #'car below)
                       :initial-value (and (definition-entry-p e) (list k)))
               ;; A TH-DED whose discharge was not expanded into a real
               ;; proof trusts its Deduction Theorem cases.
               (or (and (eq kind 'th-ded) (not (deduction-entry-expanded-p e)))
                   (some #'cdr below))))))))

(defun build-deps (ledger)
  "The citation graph of LEDGER. An entry only cites earlier ones, so one
pass in admission order is enough."
  (let ((cites (make-hash-table)) (cited-by (make-hash-table)) (foundations (make-hash-table)))
    (dolist (e (ledger-entries ledger))
      (let* ((k (entry-k e)) (cs (direct-citations e ledger)))
        (setf (gethash k cites) cs
              (gethash k foundations) (own-foundations e cs foundations))
        (dolist (c cs) (push k (gethash c cited-by)))))
    (make-deps :cites cites :cited-by cited-by :foundations foundations :ledger ledger)))

(defun entry-foundations (d k)
  "(VALUES KS DEDUCTION-TRUSTED-P): the axioms, inference rules and
definitions entry K rests on."
  (destructuring-bind (&optional ks . trusted) (gethash k (deps-foundations d))
    (values ks trusted)))

(defun reachable-citers (d k through-p)
  "The entries that cite K, and those that cite them in turn wherever
THROUGH-P is true of the entry in between. Each once, in no fixed order."
  (let ((seen (make-hash-table)))
    (labels ((visit (c)
               (unless (gethash c seen)
                 (let ((e (ledger-entry (deps-ledger d) c)))
                   (setf (gethash c seen) e)
                   (when (funcall through-p e) (visit-citers c)))))
             (visit-citers (c) (mapc #'visit (gethash c (deps-cited-by d)))))
      (visit-citers k))
    (loop for e being the hash-values of seen collect e)))

(defun entry-used-by (d k)
  "The numbers of the entries that cite K directly, with auxiliary citers
replaced by the entries that use them."
  (sort (mapcar #'entry-k (remove-if #'entry-aux-p (reachable-citers d k #'entry-aux-p))) #'<))

(defun entry-dependents-count (d k)
  "How many non-auxiliary derived entries depend on K, directly or not."
  (count-if (lambda (e) (and (derived-kind-p (entry-kind e)) (not (entry-aux-p e))))
            (reachable-citers d k (constantly t))))
