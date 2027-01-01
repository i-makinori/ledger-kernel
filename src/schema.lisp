;;;; schema.lisp -- instances of a theorem's schematic symbols

(in-package :ledger-kernel)

;;; A stored theorem is a schema in its atomic-wff symbols (A, B, ...) and
;;; its predicate schema symbols (P). Citing it finds values for them and
;;; instantiates the stored proof. A predicate schema P is bound to a
;;; lambda (:LAMBDA (x1 ... xn) BODY); (P t1 ... tn) then stands for BODY
;;; with t1..tn substituted simultaneously for x1..xn. Nothing here is
;;; trusted: the instantiated proof is checked in full (citation.lisp).

(defun lambda-binding-p (x)
  "T iff X has the shape (:LAMBDA params body)."
  (and (consp x) (eq (car x) :lambda) (= (length x) 3) (listp (second x))))

(defun schema-beta (lam args)
  "Lambda binding LAM applied to ARGS; NIL on arity mismatch."
  (destructuring-bind (params body) (cdr lam)
    (and (= (length params) (length args))
         (substitute-wff-multi params args body))))

(defun distinct-variables-p (xs ledger)
  "T iff XS are pairwise distinct declared variables."
  (and (every (lambda (x) (and (symbolp x) (variable-p x ledger))) xs)
       (distinct-p xs)))

(defun match-schema-atoms (pat expr ledger &optional (binds nil))
  "Like MATCH-TEMPLATE, for a stored theorem's schema. Object variables are
matched literally. Both sides are kernel forms; a binder on both sides is
opened with the same fresh variable, so (P (:bv 0)) against (.in (:bv 0) v1)
becomes (P %n) against (.in %n v1). An atomic symbol can therefore never
capture a bound variable; dependence on one is written P(x)."
  (cond
    ((match-fail-p binds) +fail+)
    ((and (symbolp pat) (atomic-wff-symbol-p pat ledger))
     (let ((existing (lookup-binding pat binds)))
       (cond (existing (if (equal (cdr existing) expr) binds +fail+))
             ((locally-closed-p expr) (acons pat expr binds))
             (t +fail+))))
    ((atom pat) (if (equal pat expr) binds +fail+))
    ((db-binder-p pat)
     (if (and (db-binder-p expr) (eq (first pat) (first expr)))
         (let* ((n (next-fresh binds pat expr)) (v (fresh-var n)))
           (match-schema-atoms (db-open (second pat) v) (db-open (second expr) v) ledger
                               (acons :next-fresh (1+ n) binds)))
         +fail+))
    ((predicate-schema-arity (car pat) ledger)
     (match-predicate-schema pat expr ledger binds))
    ((consp expr)
     (match-schema-atoms (cdr pat) (cdr expr) ledger
                         (match-schema-atoms (car pat) (car expr) ledger binds)))
    (t +fail+)))

(defun match-predicate-schema (pat expr ledger binds)
  "MATCH-SCHEMA-ATOMS for PAT = (P t1 ... tn). If P is bound, its instance
must equal EXPR. If not, P := (lambda (t1..tn) EXPR), provided the ti are
distinct variables (then the solution is unique); otherwise the citation
must give P by :INST."
  (let ((existing (lookup-binding (car pat) binds))
        (args (instantiate-schema-atoms (cdr pat) binds)))
    (cond
      ((/= (length args) (predicate-schema-arity (car pat) ledger)) +fail+)
      ((not (locally-closed-p expr)) +fail+)
      (existing
       (if (and (lambda-binding-p (cdr existing))
                (equal (schema-beta (cdr existing) args) expr))
           binds
           +fail+))
      ((distinct-variables-p args ledger)
       (acons (car pat) (list :lambda args expr) binds))
      (t +fail+))))

(defun match-schemas (pats exprs ledger binds)
  "MATCH-SCHEMA-ATOMS for two lists of the same length, threading BINDS."
  (if (/= (length pats) (length exprs))
      +fail+
      (reduce (lambda (binds pair) (match-schema-atoms (car pair) (cdr pair) ledger binds))
              (mapcar #'cons pats exprs)
              :initial-value binds)))

(defun instantiate-schema-atoms (template binds)
  "Instantiate TEMPLATE under BINDS from MATCH-SCHEMA-ATOMS. Unbound schema
symbols are left as-is; unchanged parts are shared with TEMPLATE. Values
are locally closed, so they can be put under a binder as they are. Only a
predicate schema's arguments may hold an index, so when BINDS has a
lambda, each binder is opened with a fresh variable and closed again."
  (if (some (lambda (b) (lambda-binding-p (cdr b))) binds)
      (instantiate-opening-binders template binds (next-fresh binds template))
      (labels ((inst (x)
                 (cond
                   ((consp x) (recons x (inst (car x)) (inst (cdr x))))
                   ((and x (symbolp x) (not (keywordp x)))
                    (let ((b (lookup-binding x binds))) (if b (cdr b) x)))
                   (t x))))
        (inst template))))

(defun instantiate-opening-binders (template binds next)
  "INSTANTIATE-SCHEMA-ATOMS where BINDS may hold lambdas; binders are opened
with the fresh variables from %NEXT on."
  (labels ((inst (x)
             (cond
               ((atom x)
                (let ((b (and x (symbolp x) (not (keywordp x)) (lookup-binding x binds))))
                  (if b (cdr b) x)))
               ((db-binder-p x)
                (let ((v (fresh-var next)))
                  (list (first x)
                        (db-close (instantiate-opening-binders (db-open (second x) v) binds (1+ next))
                                  v))))
               (t
                (let ((lam (and (symbolp (car x)) (cdr (lookup-binding (car x) binds)))))
                  (or (and (lambda-binding-p lam) (schema-beta lam (mapcar #'inst (cdr x))))
                      (if (lambda-binding-p lam)
                          x
                          (recons x (inst (car x)) (inst (cdr x))))))))))
    (inst template)))
