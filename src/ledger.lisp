;;;; ledger.lisp -- the ledger: entries, indexes, views

(in-package :ledger-kernel)

;;; ENTRY-K       -- 1-based position in the ledger (Goedel's y).
;;; ENTRY-KIND    -- WFF?, TERM?, IRULE, AXIOM, TH, VARIABLE-SYMBOL, ...
;;; ENTRY-PAYLOAD -- for rule-like kinds (NAME SIDE-CONDITIONS FORM); for
;;;                  TH (NAME PROOF); for symbol kinds the symbol, or
;;;                  (NAME ARITY).
;;; ENTRY-ORIGIN  -- (:PRIMITIVE . note), (:DERIVED <k-proof>) or (:DECLARED).
;;;                  A derived entry keeps its proof so it can always be
;;;                  re-checked.
;;; ENTRY-MEMOIZABLE -- for TH, whether its re-verification may be
;;;                  answered from a cache (memoization.lisp).
;;; ENTRY-FRESH   -- for TH, a number N such that no %N or above is in its
;;;                  proof, so that a citation need not look for one.

(defstruct (entry (:constructor %make-entry (k kind payload origin memoizable &optional (fresh 0))))
  (k 0 :type integer :read-only t)
  (kind nil :read-only t)
  (payload nil :read-only t)
  (origin nil :read-only t)
  (memoizable nil :read-only t)
  (fresh 0 :read-only t))

;;; Print only a summary; the default printer would dump whole proofs.
(defmethod print-object ((e entry) stream)
  (print-unreadable-object (e stream :type t)
    (format stream "K=~D KIND=~S ORIGIN=~S" (entry-k e) (entry-kind e) (car (entry-origin e)))))

(defun entry-name (e)
  "What E is called: an abbreviation by its head, a symbol by itself, and
anything else by the name it was given."
  (let ((payload (entry-payload e)))
    (cond ((atom payload) payload)
          ((consp (first payload)) (car (first payload))) ; ((HEAD ARG...) BODY)
          (t (first payload)))))

(defun entry-rule-name (e)
  "The name by which rule-like or derived entry E is cited."
  (first (entry-payload e)))

;;; A ledger is an immutable value: LEDGER-APPEND returns a new one, so old
;;; ledgers stay valid and nothing is hidden in global state.
;;;   COUNT       -- entries ever appended (ignoring BOUND).
;;;   ALL         -- treap k -> entry.
;;;   BY-KIND     -- alist kind -> treap (k -> entry).
;;;   BY-NAME     -- name -> the citable entries of that name, newest first.
;;;   VOCABULARY  -- what the language is (vocabulary.lisp).
;;;   BOUND       -- NIL, or B: only entries with K < B may justify a step
;;;                  (ENTRIES-UPTO). Readers prune by it, so setting it
;;;                  rebuilds nothing.

(defstruct (ledger (:constructor %make-ledger (count all by-kind by-name vocabulary bound)))
  (count 0 :type integer :read-only t)
  (all nil :read-only t)
  (by-kind nil :read-only t)
  (by-name nil :read-only t)
  (vocabulary nil :read-only t)
  (bound nil :read-only t))

(defmethod print-object ((l ledger) stream)
  (print-unreadable-object (l stream :type t)
    (format stream "~D ~:[entries~;entry~]~@[, bound<~D~]"
            (ledger-count l) (= (ledger-count l) 1) (ledger-bound l))))

(defun empty-ledger ()
  "The starting point of every ledger: no entries, no bound."
  (%make-ledger 0 nil nil nil (make-vocabulary) nil))

(defun citable-kind-p (kind)
  "Kinds whose entries a proof line cites by name."
  (member kind '(axiom irule th) :test #'eq))

(defun vocabulary-kind-p (kind)
  "Kinds that only say what is well-formed, as opposed to kinds that
justify proof steps (AXIOM, IRULE, TH, ...)."
  (member kind '(atomic-wff-symbol variable-symbol predicate-schema-symbol wff? term? var?
                 abbreviation meta-predicate meta-constructor)
          :test #'eq))

(defun derived-kind-p (kind) (eq kind 'th))

(defun ledger-append (ledger kind payload origin)
  "The only way to add an entry: a new ledger with entry K = 1 + COUNT
appended and every index extended, in O(log n). Signals an error on a
bounded view."
  (when (ledger-bound ledger)
    (error "LEDGER-APPEND: cannot append to a bound (read-only) ledger view."))
  (let* ((k (1+ (ledger-count ledger)))
         (e (%make-entry k kind payload origin
                         (and (derived-kind-p kind) (memoizable-proof-p (second payload) ledger))
                         (if (derived-kind-p kind) (next-fresh-index payload) 0)))
         (by-kind (ledger-by-kind ledger))
         (by-name (ledger-by-name ledger))
         (name (and (citable-kind-p kind) (car payload))))
    (%make-ledger k
                  (treap-insert (ledger-all ledger) k e)
                  (alist-put by-kind kind (treap-insert (alist-get by-kind kind) k e))
                  (if name
                      (name-put by-name name (cons e (name-get by-name name)))
                      by-name)
                  (if (vocabulary-kind-p kind)
                      (extend-vocabulary (ledger-vocabulary ledger) e)
                      (ledger-vocabulary ledger))
                  nil)))

;;; --- Reading ----------------------------------------------------------------

(defun entries-upto (k ledger)
  "O(1) read-only view of LEDGER in which only entries before K justify
anything; a stored proof is re-checked against it, so it cannot cite
itself or anything later. Vocabulary ignores the bound, so an early
theorem can be re-checked at an instance using later symbols. This is
sound: well-formedness justifies nothing by itself."
  (%make-ledger (ledger-count ledger) (ledger-all ledger) (ledger-by-kind ledger)
                (ledger-by-name ledger) (ledger-vocabulary ledger)
                (if (ledger-bound ledger) (min k (ledger-bound ledger)) k)))

(defun ledger-entries (ledger)
  "Every entry of LEDGER below its bound, in admission order."
  (treap-values-below (ledger-all ledger) (ledger-bound ledger)))

(defun ledger-entry (ledger k)
  "Entry number K of LEDGER, or NIL."
  (treap-find (ledger-all ledger) k))

(defun entries-of-kind (kind ledger)
  "Entries of KIND, in admission order; vocabulary kinds ignore the bound."
  (treap-values-below (alist-get (ledger-by-kind ledger) kind)
                      (if (vocabulary-kind-p kind) nil (ledger-bound ledger))))

(defun entries-named (name kinds ledger)
  "Entries cited as NAME whose kind is one of KINDS, in admission order."
  (let ((bound (ledger-bound ledger)) (found nil))
    (dolist (e (name-get (ledger-by-name ledger) name) found)
      (when (and (member (entry-kind e) kinds :test #'eq)
                 (or (null bound) (< (entry-k e) bound)))
        (push e found)))))

(defun derived-entries (name ledger)
  "The TH entries cited as NAME."
  (entries-named name '(th) ledger))

;;; Gamma (the open hypotheses) is not stored here: it is the OPEN-HYPS
;;; argument threaded from %CHECK-K-PROOF to the meta-predicates.
;;;
;;; :PRIMITIVE entries come only from loading a .system file
;;; (system-spec.lisp). After that a ledger grows by checked theorems
;;; (admission.lisp) and fresh declarations (vocabulary.lisp).
