;;;; remember.lisp -- answering a question once

(in-package :ledger-kernel)

;;; Checking asks the same questions very often: is this formula a wff, is this
;;; instance of a cited proof right? Where the answer depends on nothing but
;;; the question, it can be kept. What is kept is decided where REMEMBERED is
;;; called: in judgement.lisp and memoization.lisp.
;;;
;;; Answers live only as long as one check or one load (WITH-VERDICT-CACHE):
;;; nothing is remembered between them, and threads never share any.

(defparameter *memoize-citations* t
  "What is remembered of cited proofs: T, those that the policy of
memoization.lisp allows; :ALL, every one; NIL, nothing of any kind. No value
changes a verdict. :ALL is for programs that make proofs, which are checked
once more, under the policy, when they are loaded.")

(defvar *verdicts* nil
  "The answers kept, bound by WITH-VERDICT-CACHE; NIL outside of it: a hash
table from the TREE-HASH of each question to a list of (QUESTION . ANSWER).")

(defmacro with-verdict-cache (() &body body)
  "Run BODY with a cache: the one already in use, or a new one that ends with
BODY."
  `(let ((*verdicts* (or *verdicts* (and *memoize-citations* (make-hash-table)))))
     ,@body))

(defun tree-hash (tree)
  "A number that is the same for EQUAL trees. All leaves count: an EQUAL hash
table looks only at the outermost part, which most formulas have in common."
  (declare (optimize speed))
  (let ((hash 5))
    (declare (type (unsigned-byte 32) hash))
    (labels ((mix (n)
               (declare (type (unsigned-byte 32) n))
               (setf hash (logand (+ (* hash 16777619) n 1) #xffffffff)))
             (walk (x)
               (loop while (consp x)
                     do (mix 1)
                        (walk (car x))
                        (setf x (cdr x)))
               (mix (logand (sxhash x) #xffffffff))))
      (declare (inline mix))
      (walk tree)
      hash)))

(defun remembered (question compute)
  "The answer to QUESTION, a tree: the one kept, or that of calling COMPUTE.
Two questions are the same only if they are EQUAL; the hash merely says where
to look."
  (if *verdicts*
      (let* ((hash (tree-hash question))
             (known (assoc question (gethash hash *verdicts*) :test #'equal)))
        (if known
            (cdr known)
            (let ((answer (funcall compute)))
              (push (cons question answer) (gethash hash *verdicts*))
              answer)))
      (funcall compute)))
