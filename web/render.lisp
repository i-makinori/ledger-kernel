;;;; render.lisp -- formulas in textbook notation
;;;;
;;;;   (.to A B)            A → B          (.forall x A)   ∀x A
;;;;   (.neg A)             ¬A             (.exists x A)   ∃x A
;;;;   (.and A B)           A ∧ B          (.exists1 x A)  ∃!x A
;;;;   (.or A B)            A ∨ B          (.iota x A)     ιx A
;;;;   (.iff A B)           A ↔ B          (.eq s t)       s = t
;;;;   (.in s t)            s ∈ t          (empty)         ∅
;;;;   (.le s t)            s ≤ t          (.lt s t)       s < t
;;;;   (.neg (.in s t))     s ∉ t          (.neg (.eq s t)) s ≠ t
;;;;   (+ s t) / (* s t)    s + t / s · t  (S t) / zero    S(t) / 0
;;;;   (f t1 .. tn)         f(t1, .., tn)  v0, v12         v₀, v₁₂
;;;;
;;;; Precedence: ¬ and the quantifiers bind tightest, then ∧, ∨, →, ↔
;;;; (→ associates to the right). A quantified formula is still put in
;;;; parentheses as an operand of a binary connective, so the scope of ∀x is
;;;; never left for the reader to guess.
;;;;
;;;; A formula is first rendered to a MARKUP: a string, a list of markups, or
;;;; (:SYMBOL sym text), a piece of text that stands for the symbol SYM. From
;;;; that come the plain text (RENDER-FORMULA) and the text in pieces linked
;;;; to the entries that introduced the symbols (RENDER-FORMULA-SEGMENTS).
;;;; The renderer never fails: what it does not recognise is printed as an
;;;; S-expression, so half-typed input in the editor still displays.

(in-package :ledger-kernel)

(defparameter *binary-connectives*
  ;; head  symbol  precedence  left-min  right-min   (higher binds tighter)
  '((@vdash "⊢" 0 1 1)               ; a Deduction Theorem case, H ⊢ A
    (.iff "↔" 1 2 2)
    (.to  "→" 2 3 2)
    (.or  "∨" 3 3 4)
    (.and "∧" 4 4 5)))

(defparameter *quantifiers*
  '((.forall "∀") (.exists "∃") (.exists1 "∃!") (.iota "ι")))

(defparameter *relations*
  ;; head  symbol  negated symbol
  '((.eq "=" "≠") (.in "∈" "∉") (.le "≤") (.lt "<")))

(defparameter *infix-terms* '((+ "+") (* "·")))

(defparameter *constants* '((zero . "0") (s . "S")))

;;; --- Text -------------------------------------------------------------------

(defun subscript-digits (string)
  (map 'string (lambda (c)
                 (let ((digit (digit-char-p c)))
                   (if digit (char "₀₁₂₃₄₅₆₇₈₉" digit) c)))
       string))

(defun bv-case (string)
  "STRING with each ?bv<digit> (a printed ?BVn) written ?bV<digit>. The
Lisp reader does not distinguish case, so this is display only."
  (with-output-to-string (out)
    (loop with start = 0
          for hit = (search "?bv" string :start2 start :test #'char-equal)
          while hit
          do (write-string string out :start start :end hit)
             (let ((end (+ hit 3)))
               (write-string (if (and (< end (length string))
                                      (digit-char-p (char string end))
                                      (or (= hit 0) (not (alphanumericp (char string (1- hit))))))
                                 "?bV"
                                 (subseq string hit end))
                             out)
               (setf start end))
          finally (write-string string out :start start))))

(defun render-sexp (x)
  "X printed as an S-expression."
  (let ((*package* (find-package :ledger-kernel))
        (*print-case* :downcase)
        (*print-pretty* nil))
    (bv-case (prin1-to-string x))))

(defun plain-name-p (sym)
  "T iff SYM's name can be shown as it is without being taken for something
else: letters, digits and a few signs, in upper case as the reader gives
them. So |one| is not shown like ONE, nor |0 = S(0)| like a formula."
  (let ((name (symbol-name sym)))
    (and (string/= name "")
         (notevery #'digit-char-p name)
         (every (lambda (c) (find c "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-_./?!@%")) name))))

(defun barred-name (sym)
  "SYM's name between bars, every character that is not printable ASCII given
by its code: letters of other scripts can look the same."
  (with-output-to-string (out)
    (write-char #\| out)
    (loop for c across (symbol-name sym)
          do (if (char<= #\Space c #\~)
                 (write-char c out)
                 (format out "\\u{~X}" (char-code c))))
    (write-char #\| out)))

(defun name-text (x)
  "An entry's name X as shown in lists."
  (if (and x (symbolp x) (not (plain-name-p x))) (barred-name x) (render-sexp x)))

(defun symbol-text (sym ledger)
  "How the symbol SYM is written."
  (let ((name (symbol-name sym)))
    (cond
      ((not (plain-name-p sym)) (barred-name sym))
      ((bound-pattern-variable-name-p sym)
       (concatenate 'string "?bV" (subscript-digits (subseq name 3))))
      ((pat-var-p sym) name)
      ((and ledger (variable-p sym ledger)) ; v0 -> v₀
       (subscript-digits (string-downcase name)))
      ((cdr (assoc sym *constants*)))
      ((and ledger (or (atomic-wff-symbol-p sym ledger) (predicate-schema-arity sym ledger))) name)
      (t (string-downcase name)))))

;;; --- Markup -----------------------------------------------------------------

(defun symbol-markup (sym ledger)
  (if (pat-var-p sym)
      (symbol-text sym ledger)
      (list :symbol sym (symbol-text sym ledger))))

(defun operator-markup (head text)
  (list " " (list :symbol head text) " "))

(defun application-p (x table n)
  "X's row in TABLE if X is a head of TABLE applied to N arguments."
  (and (consp x) (proper-list-p x) (= (length x) (1+ n))
       (assoc (car x) table)))

(defun operand-markup (f min-prec ledger)
  "F, parenthesised if it binds more loosely than MIN-PREC."
  (multiple-value-bind (markup prec) (formula-markup f ledger)
    (if (< prec min-prec) (list "(" markup ")") markup)))

(defun infix-markup (term symbol ledger)
  "s + t; the operands keep their own parentheses: (a + b) · c."
  (list (values (formula-markup (second term) ledger))
        (operator-markup (first term) symbol)
        (values (formula-markup (third term) ledger))))

(defun term-markup (term ledger)
  "A term where it needs no parentheses of its own (a side of = or ∈, a
function argument): s + t rather than (s + t)."
  (let ((infix (application-p term *infix-terms* 2)))
    (if infix
        (infix-markup term (second infix) ledger)
        (values (formula-markup term ledger)))))

(defun relation-markup (relation symbol ledger)
  (list (term-markup (second relation) ledger)
        (operator-markup (first relation) symbol)
        (term-markup (third relation) ledger)))

(defun negation-markup (arg ledger)
  "(VALUES markup precedence) of ¬ARG; ¬(s = t) is s ≠ t."
  (let ((negated (third (application-p arg *relations* 2))))
    (if negated
        (values (relation-markup arg negated ledger) 6)
        (values (list '(:symbol .neg "¬")
                      (operand-markup arg (if (and (consp arg) (assoc (car arg) *quantifiers*)) 0 5)
                                      ledger))
                5))))

(defun quantifier-markup (f symbol ledger)
  "∀x A for a tight body (atom, ¬, another quantifier), ∀x(A → B) otherwise."
  (destructuring-bind (head var body) f
    (let ((markup (operand-markup body 0 ledger)))
      (list (list :symbol head symbol) (symbol-markup var ledger)
            (if (and (consp body) (assoc (car body) *binary-connectives*))
                (list "(" markup ")")
                (list " " markup))))))

(defun formula-markup (f ledger)
  "(VALUES markup precedence) of the formula or term F."
  (flet ((applied (table n) (application-p f table n)))
    (let (row)
      (cond
        ((null f) (values "()" 10))
        ((symbolp f) (values (symbol-markup f ledger) 10))
        ((not (proper-list-p f)) (values (render-sexp f) 10))
        ((setf row (applied *binary-connectives* 2))
         (destructuring-bind (symbol prec left-min right-min) (cdr row)
           (values (list (operand-markup (second f) left-min ledger)
                         (operator-markup (first f) symbol)
                         (operand-markup (third f) right-min ledger))
                   prec)))
        ((applied '((.neg)) 1) (negation-markup (second f) ledger))
        ((and (setf row (applied *quantifiers* 2)) (symbolp (second f)))
         ;; 1.5: parenthesised as an operand of a connective, bare at top level
         (values (quantifier-markup f (second row) ledger) 1.5))
        ((setf row (applied *relations* 2))
         (values (relation-markup f (second row) ledger) 6))
        ((setf row (applied *infix-terms* 2))
         (values (list "(" (infix-markup f (second row) ledger) ")") 10))
        ((applied '((empty)) 0) (values '(:symbol empty "∅") 10))
        ;; substitution in axiom/rule schemas: (@subst x t A) as A[t/x]
        ((applied '((@subst)) 3)
         (values (list (operand-markup (fourth f) 10 ledger)
                       "[" (term-markup (third f) ledger) "/" (term-markup (second f) ledger) "]")
                 10))
        ;; predicate schema, predicate or function application
        ((symbolp (first f))
         (values (list (symbol-markup (first f) ledger) "("
                       (loop for (arg . more) on (rest f)
                             collect (term-markup arg ledger)
                             when more collect ", ")
                       ")")
                 10))
        (t (values (render-sexp f) 10))))))

(defun markup-segments (markup entry-of)
  "MARKUP as a list of (TEXT . K-or-NIL): K is what the function ENTRY-OF
gives for a symbol. Neighbouring unlinked pieces are joined."
  (let ((pieces nil))
    (labels ((add (text k)
               (if (and (null k) pieces (null (cdr (first pieces))))
                   (setf (first pieces) (cons (concatenate 'string (car (first pieces)) text) nil))
                   (push (cons text k) pieces)))
             (walk (m)
               (cond ((stringp m) (add m nil))
                     ((eq (car m) :symbol) (add (third m) (funcall entry-of (second m))))
                     (t (mapc #'walk m)))))
      (walk markup)
      (nreverse pieces))))

(defun render-formula-segments (formula ledger entry-of)
  "FORMULA as (TEXT . K-or-NIL) pieces (MARKUP-SEGMENTS)."
  (markup-segments (handler-case (values (formula-markup formula ledger))
                     (error () (render-sexp formula)))
                   entry-of))

(defun render-formula (formula &optional ledger)
  "FORMULA as a string in textbook notation."
  (format nil "~:{~A~}" (mapcar (lambda (piece) (list (car piece)))
                                (render-formula-segments formula ledger (constantly nil)))))
