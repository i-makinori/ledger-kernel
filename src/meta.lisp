;;;; meta.lisp -- meta-forms: side conditions (@...?) and @subst, on kernel
;;;; (de Bruijn) formulas

(in-package :ledger-kernel)

;;; In kernel form a bound variable is an index, never a symbol. So "the
;;; free variables" are the variable symbols that occur, and substitution
;;; is plain replacement -- neither needs to know where the binders are.

(defun free-vars (expr ledger)
  "The variables (declared, or fresh %n) occurring in kernel form EXPR."
  (distinct-leaves (lambda (x) (and x (symbolp x) (variable-p x ledger))) expr))

(defun substitute-wff (var term wff)
  "Kernel form WFF with TERM replacing the variable VAR. TERM is locally
closed, so this is capture-free by construction."
  (labels ((walk (x)
             (cond ((eq x var) term)
                   ((consp x) (recons x (walk (car x)) (walk (cdr x))))
                   (t x))))
    (walk wff)))

(defun substitute-wff-multi (vars terms wff)
  "WFF with TERMS replacing VARS simultaneously."
  (labels ((walk (x)
             (if (consp x)
                 (recons x (walk (car x)) (walk (cdr x)))
                 (let ((i (and x (position x vars :test #'eq))))
                   (if i (nth i terms) x)))))
    (walk wff)))

;;; Meta-predicates take the open hypotheses first, then the rule's arguments.

(defun meta-not-free-in? (open-hyps var wff)
  "@not-free-in?: T iff VAR is not free in WFF."
  (declare (ignore open-hyps))
  (not (occurs-symbol-p var wff)))

(defun meta-not-free-in-dependencies? (open-hyps var)
  "@not-free-in-dependencies?: Gen's restriction. T iff VAR is free in none
of the hypotheses open at this point of the current proof."
  (not (occurs-symbol-p var open-hyps)))

(defun meta-subst-ok? (open-hyps var term wff)
  "@subst-ok?: T iff substituting TERM for VAR in WFF can capture nothing:
TERM and WFF are locally closed and VAR is a symbol. It holds for every
formula the kernel builds; it is checked anyway, so that a bug in opening
binders is caught here instead of admitting a captured instance."
  (declare (ignore open-hyps))
  (and var (symbolp var)
       (locally-closed-p term)
       (locally-closed-p wff)))

(defun meta-substitutes? (open-hyps var term wff result)
  "@substitutes?: T iff RESULT = WFF with TERM substituted for VAR. Checked
after matching, so RESULT can be bound before TERM is known."
  (declare (ignore open-hyps))
  (equal (substitute-wff var term wff) result))

(defparameter *meta-predicates*
  '((@not-free-in? 2 . meta-not-free-in?)
    (@not-free-in-dependencies? 1 . meta-not-free-in-dependencies?)
    (@subst-ok? 3 . meta-subst-ok?)
    (@substitutes? 4 . meta-substitutes?))
  "(NAME ARITY . FUNCTION) for every side condition the kernel can compute.
A .system file declares the ones its rules use (system-spec.lisp).")

(defparameter *meta-constructors*
  '((@subst 3 . substitute-wff))
  "(NAME ARITY . FUNCTION) for every meta-form computed inside a pattern.")

(declaim (inline meta-constructor))
(defun meta-constructor (sym)
  "The function computing meta-constructor SYM, or NIL."
  (cddr (assoc sym *meta-constructors* :test #'eq)))

(defun meta-predicate (sym)
  "The function computing meta-predicate SYM, or NIL."
  (cddr (assoc sym *meta-predicates* :test #'eq)))
