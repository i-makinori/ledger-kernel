;;;; pattern.lisp -- matching a rule's pattern against a formula

(in-package :ledger-kernel)

;;; Pattern variables are symbols named ?... (?A, ?x). Matching returns an
;;; alist of (pat-var . value) or the sentinel +FAIL+; NIL cannot signal
;;; failure because it is the valid "matched, no bindings" result. The
;;; binding :NEXT-FRESH holds the number of the next fresh variable: each
;;; opening of a binder takes one. The caller starts it above every %n in
;;; play, so the choice depends only on the input, and a re-check repeats it.

(defconstant +fail+ '+fail+)

(declaim (inline match-fail-p lookup-binding))
(defun match-fail-p (x) (eq x +fail+))

(defun lookup-binding (var binds)
  (assoc var binds :test #'eq))

(defun fresh-binds (next)
  "Empty bindings whose first fresh variable is %NEXT."
  (list (cons :next-fresh next)))

(defun next-fresh (binds &rest trees)
  "The number of the next fresh variable: what BINDS says, or else the
first above everything in BINDS and TREES."
  (or (cdr (lookup-binding :next-fresh binds))
      (apply #'next-fresh-index binds trees)))

(defun pattern-binder-p (pat)
  "T iff PAT is a binder over a pattern variable, (Q ?x P)."
  (and (named-binder-p pat) (pat-var-p (second pat))))

(defun instantiate-with-binds (pat binds)
  "Replace bound pattern variables in PAT; unbound ones are left as-is.
A pattern binder (Q ?x P) whose ?x is bound to a variable v becomes the
kernel binder (Q (DB-CLOSE P' v)) -- e.g. IOTA's (.iota ?x ?A)."
  (cond
    ((pat-var-p pat)
     (let ((b (lookup-binding pat binds)))
       (if b (cdr b) pat)))
    ((atom pat) pat)
    ((pattern-binder-p pat)
     (let ((v (cdr (lookup-binding (second pat) binds))))
       (if (and v (symbolp v))
           (list (first pat) (db-close (instantiate-with-binds (third pat) binds) v))
           (recons pat (first pat) (instantiate-with-binds (cdr pat) binds)))))
    ((named-binder-p pat) (instantiate-with-binds (pattern->db pat) binds))
    (t (recons pat (instantiate-with-binds (car pat) binds)
               (instantiate-with-binds (cdr pat) binds)))))

(defun expand-meta-constructors (form binds)
  "FORM with each meta-constructor call, e.g. (@subst ?x ?t ?A), replaced
by its value, its arguments instantiated under BINDS."
  (cond
    ((atom form) form)
    ((meta-constructor (car form))
     (apply (meta-constructor (car form))
            (mapcar (lambda (a) (instantiate-with-binds a binds)) (cdr form))))
    (t (recons form (expand-meta-constructors (car form) binds)
               (expand-meta-constructors (cdr form) binds)))))

(defun match-template (pat expr &optional (binds nil) inside-binder)
  "Match PAT against the locally closed EXPR, extending BINDS; returns
bindings or +FAIL+. A repeated pattern variable must match EQUAL values.

A meta-constructor call in PAT, e.g. (@subst ?x ?t ?A), is computed and
its value matched; if an argument is still unbound at that point (matching
is left to right) the match fails rather than solving for it.

A pattern binder (Q ?x P) matches a kernel binder (Q BODY) by opening
BODY. If ?x is already bound to a variable v (Gen's x), v must not occur
in BODY and BODY is opened with v; otherwise ?x is bound to a fresh
variable and BODY is opened with that.

A pattern variable only ever binds a locally closed value. Every part of
EXPR is one, except the inside of a binder reached without opening it;
INSIDE-BINDER says that we are there, and only then is it checked."
  (cond
    ((match-fail-p binds) +fail+)
    ((pat-var-p pat)
     (let ((existing (lookup-binding pat binds)))
       (cond (existing (if (equal (cdr existing) expr) binds +fail+))
             ((and inside-binder (not (locally-closed-p expr))) +fail+)
             (t (acons pat expr binds)))))
    ((atom pat) (if (equal pat expr) binds +fail+))
    ((pattern-binder-p pat)
     (if (and (db-binder-p expr) (eq (first pat) (first expr)))
         (match-pattern-binder pat expr binds inside-binder)
         +fail+))
    ;; A binder over a concrete variable: convert it, match structurally.
    ((named-binder-p pat) (match-template (pattern->db pat) expr binds inside-binder))
    ((meta-constructor (car pat))
     (let ((args (mapcar (lambda (a) (instantiate-with-binds a binds)) (cdr pat))))
       (if (some-leaf #'pat-var-p args)
           +fail+
           (match-template (apply (meta-constructor (car pat)) args) expr binds inside-binder))))
    ((consp expr)
     (let ((inside-binder (or inside-binder (db-binder-p expr))))
       (match-template (cdr pat) (cdr expr)
                       (match-template (car pat) (car expr) binds inside-binder)
                       inside-binder)))
    (t +fail+)))

(defun match-pattern-binder (pat expr binds inside-binder)
  "MATCH-TEMPLATE for (Q ?x P) against the kernel binder EXPR of the same Q."
  (destructuring-bind (x p) (cdr pat)
    (let ((body (second expr))
          (existing (lookup-binding x binds)))
      (if existing
          (let ((v (cdr existing)))
            (if (and v (symbolp v) (not (occurs-symbol-p v body)))
                (match-template p (db-open body v) binds inside-binder)
                +fail+))
          (let* ((n (next-fresh binds expr))
                 (v (fresh-var n)))
            (match-template p (db-open body v)
                            (list* (cons x v) (cons :next-fresh (1+ n)) binds)
                            inside-binder))))))

(defun match-templates (pats vals binds)
  "MATCH-TEMPLATE each of PATS against the same-position VALS, threading
BINDS. +FAIL+ on any mismatch or a length difference."
  (cond
    ((match-fail-p binds) +fail+)
    ((and (null pats) (null vals)) binds)
    ((or (null pats) (null vals)) +fail+)
    (t (match-templates (cdr pats) (cdr vals) (match-template (car pats) (car vals) binds)))))
