;;;; tree.lisp -- walking S-expressions
;;;;
;;;; Formulas, proofs and rules are all trees of conses. These are the walks
;;;; the rest of the system shares; none of them changes its argument.

(in-package :ledger-kernel)

(declaim (inline recons))
(defun recons (x a d)
  "(CONS A D), or the cons X itself when that is what it already holds. A
walk built on it returns the parts it did not change, not copies."
  (if (and (eq a (car x)) (eq d (cdr x))) x (cons a d)))

(defun map-list-parts (fn end x)
  "X with FN applied to its elements. END is asked at X and at each of its
tails: if its second value is true, the first one stands for that tail and
the walk stops. An atom must end it. The walk loops along the list, so the
length of a proof costs no stack."
  (loop with done = nil
        for tail = x then (cdr tail)
        do (multiple-value-bind (value end-p) (funcall end tail)
             (when end-p (return (revappend done value))))
           (push (funcall fn (car tail)) done)))

(defun some-leaf (pred tree)
  "The first true value of PRED on the leaves (atoms) of TREE, or NIL."
  (if (consp tree)
      (or (some-leaf pred (car tree)) (some-leaf pred (cdr tree)))
      (funcall pred tree)))

(defun fold-leaves (fn acc tree)
  "ACC <- (FN ACC LEAF) for each leaf of TREE, left to right."
  (if (consp tree)
      (fold-leaves fn (fold-leaves fn acc (car tree)) (cdr tree))
      (funcall fn acc tree)))

(defun fold-conses (fn acc tree)
  "ACC <- (FN ACC CONS) for each cons of TREE, outermost first."
  (if (consp tree)
      (fold-conses fn (fold-conses fn (funcall fn acc tree) (car tree)) (cdr tree))
      acc))

(defun distinct-leaves (pred tree)
  "The leaves of TREE satisfying PRED, each once, in order of appearance."
  (nreverse (fold-leaves (lambda (acc x) (if (funcall pred x) (adjoin x acc :test #'eq) acc))
                         nil tree)))

(defun occurs-symbol-p (sym x)
  "T iff the symbol SYM occurs anywhere in X."
  (if (consp x)
      (or (occurs-symbol-p sym (car x)) (occurs-symbol-p sym (cdr x)))
      (eq sym x)))

(defun proper-list-p (x)
  "T iff X is a proper (NIL-terminated, finite) list."
  (and (listp x) (ignore-errors (list-length x)) t))

(defun distinct-p (list)
  "T iff no two elements of LIST are EQL."
  (= (length list) (length (remove-duplicates list))))

;;; --- Numbered names: %0, ?BV1, ?ABBREV2 ------------------------------------

(defun symbol-number (sym prefix)
  "N if the name of SYM is PREFIX followed by the digits of N, else NIL."
  (and (symbolp sym)
       (let* ((name (symbol-name sym)) (start (length prefix)) (end (length name)))
         (and (> end start)
              (char= (char name 0) (char prefix 0))
              (string= prefix name :end2 start)
              (loop for i from start below end always (digit-char-p (char name i)))
              (parse-integer name :start start)))))

(defun next-number (prefix tree)
  "The least number above that of every PREFIXn in TREE (0 if none)."
  (let ((first (char prefix 0)))
    (labels ((walk (x best)
               (cond ((consp x) (walk (cdr x) (walk (car x) best)))
                     ;; Most symbols are ruled out by their first character.
                     ((and x (symbolp x) (string/= (symbol-name x) "")
                           (char= (char (symbol-name x) 0) first))
                      (let ((n (symbol-number x prefix)))
                        (if (and n (>= n best)) (1+ n) best)))
                     (t best))))
      (walk tree 0))))
