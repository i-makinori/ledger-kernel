;;;; treap.lisp -- persistent treap used to index the ledger

(in-package :ledger-kernel)

;;; A treap is a BST on an integer KEY that is also a heap on a PRIORITY,
;;; which keeps it balanced: O(log n) insertion and bounded lookup. No
;;; operation changes a node, so old ledgers stay valid and share structure.
;;; The priority is a fixed scrambling of the key, not a random number: the
;;; same insertions always build the same treap, and no random state is used.

(defun treap-priority (key)
  "KEY scrambled (multiplicative hashing): consecutive keys get spread-out
priorities."
  (let ((x (logand (* (1+ key) #x9E3779B97F4A7C15) #xFFFFFFFFFFFFFFFF)))
    (logand (* (logxor x (ash x -32)) #xD6E8FEB86659FD93) most-positive-fixnum)))

(defstruct (treap-node (:constructor %make-treap-node (key value priority left right)))
  key value priority left right)

(defun treap-rotate-right (node)
  "Rotate NODE's left child up to the root (it outranks NODE)."
  (let ((l (treap-node-left node)))
    (%make-treap-node (treap-node-key l) (treap-node-value l) (treap-node-priority l)
                       (treap-node-left l)
                       (%make-treap-node (treap-node-key node) (treap-node-value node) (treap-node-priority node)
                                         (treap-node-right l) (treap-node-right node)))))

(defun treap-rotate-left (node)
  "Rotate NODE's right child up to the root (it outranks NODE)."
  (let ((r (treap-node-right node)))
    (%make-treap-node (treap-node-key r) (treap-node-value r) (treap-node-priority r)
                       (%make-treap-node (treap-node-key node) (treap-node-value node) (treap-node-priority node)
                                         (treap-node-left node) (treap-node-left r))
                       (treap-node-right r))))

(defun treap-insert (node key value)
  "Return a new treap with KEY -> VALUE added to NODE (NIL = empty),
replacing any existing value for KEY. Expected O(log n)."
  (cond
    ((null node) (%make-treap-node key value (treap-priority key) nil nil))
    ((< key (treap-node-key node))
     (let* ((new-left (treap-insert (treap-node-left node) key value))
            (grown (%make-treap-node (treap-node-key node) (treap-node-value node) (treap-node-priority node)
                                      new-left (treap-node-right node))))
       (if (> (treap-node-priority new-left) (treap-node-priority grown))
           (treap-rotate-right grown)
           grown)))
    ((> key (treap-node-key node))
     (let* ((new-right (treap-insert (treap-node-right node) key value))
            (grown (%make-treap-node (treap-node-key node) (treap-node-value node) (treap-node-priority node)
                                      (treap-node-left node) new-right)))
       (if (> (treap-node-priority new-right) (treap-node-priority grown))
           (treap-rotate-left grown)
           grown)))
    (t
     ;; KEY already present: replace the value, keep the priority.
     (%make-treap-node key value (treap-node-priority node) (treap-node-left node) (treap-node-right node)))))

(defun treap-values-below (node bound)
  "Values of the treap at NODE with key < BOUND (all if BOUND is NIL), in
ascending key order. Subtrees entirely >= BOUND are never visited, so the
cost is O(log n + result size); this is what makes ENTRIES-UPTO cheap."
  (labels ((walk (n tail)
             (cond
               ((null n) tail)
               ((and bound (>= (treap-node-key n) bound))
                (walk (treap-node-left n) tail))
               (t (walk (treap-node-left n) (cons (treap-node-value n) (walk (treap-node-right n) tail)))))))
    (walk node nil)))

(defun treap-find (node key)
  "The value of KEY in the treap at NODE, or NIL."
  (cond ((null node) nil)
        ((< key (treap-node-key node)) (treap-find (treap-node-left node) key))
        ((> key (treap-node-key node)) (treap-find (treap-node-right node) key))
        (t (treap-node-value node))))

;;; Persistent maps keyed by symbols. ALIST-PUT / ALIST-GET for a handful
;;; of keys (entry kinds); NAME-PUT / NAME-GET, a treap over the symbols'
;;; hash codes, for the names of a growing library.

(defun alist-put (alist key value)
  "New alist with KEY (compared with EQ) mapped to VALUE."
  (acons key value (remove key alist :key #'car :test #'eq)))

(defun alist-get (alist key)
  "Value of KEY (compared with EQ) in ALIST, or NIL."
  (cdr (assoc key alist :test #'eq)))

(defun name-get (map name)
  "Value of the symbol NAME in MAP, or NIL."
  (alist-get (treap-find map (sxhash name)) name))

(defun name-put (map name value)
  "New map with the symbol NAME mapped to VALUE."
  (let ((code (sxhash name)))
    (treap-insert map code (alist-put (treap-find map code) name value))))

;;; The same for trees compared with EQUAL. SXHASH only looks at the top of
;;; a tree, and formulas are often alike there, so the code mixes in every
;;; symbol.

(defun tree-code (tree)
  "A hash code of TREE, equal for EQUAL trees."
  (fold-leaves (lambda (code x)
                 (logand most-positive-fixnum (+ (* 31 (logand code #xFFFFFFFFFFFF)) (sxhash x))))
               7 tree))

(defun tree-get (map tree)
  "Value of TREE in MAP, or NIL."
  (cdr (assoc tree (treap-find map (tree-code tree)) :test #'equal)))

(defun tree-put (map tree value)
  "New map with TREE, which must be new to it, mapped to VALUE."
  (let ((code (tree-code tree)))
    (treap-insert map code (acons tree value (treap-find map code)))))
