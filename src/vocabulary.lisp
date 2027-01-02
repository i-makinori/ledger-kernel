;;;; vocabulary.lisp -- Sigma: the symbols and formation rules of a ledger

(in-package :ledger-kernel)

;;; Checking a formula asks these questions at every subformula, so the
;;; answers are kept ready in the ledger value, extended at each append,
;;; instead of being searched for in its entries:
;;;   ATOMS, VARIABLES -- declared symbols, in admission order.
;;;   SCHEMAS          -- (NAME ARITY) of the predicate schema symbols P:
;;;                       (P t1 ... tN) stands for any formula with N places.
;;;   ABBREVIATIONS    -- alist head -> (PARAMETERS . BODY).
;;;   FORMATIONS       -- alist kind -> alist head -> formation entries, each
;;;                       as (ENTRY . STRUCTURAL-P).
;;;   PLAIN-P          -- T if no formation rule mentions an @-form, so that what
;;;                       is well-formed depends on the vocabulary alone.
;;;   LATEST           -- the last entry that changed the vocabulary.

(defstruct (vocabulary (:constructor make-vocabulary
                           (&key atoms variables schemas abbreviations formations (plain-p t) latest)))
  (atoms nil :read-only t)
  (variables nil :read-only t)
  (schemas nil :read-only t)
  (abbreviations nil :read-only t)
  (formations nil :read-only t)
  (plain-p t :read-only t)
  (latest nil :read-only t))

(defun formation-head (x)
  "The symbol that the formation rules for X are filed under: the head of
a list, or X itself. NIL for a pattern that can match any head."
  (let ((head (if (consp x) (car x) x)))
    (and (symbolp head) (not (pat-var-p head)) (not (at-symbol-p head)) head)))

(defun structural-formation-p (e)
  "T iff formation rule E only leads from an expression to proper parts of
it, as (wff? (.to ?A ?B)) does to ?A and ?B. Going through such rules alone,
a goal can never come back."
  (destructuring-bind (name conditions (kind pattern)) (entry-payload e)
    (declare (ignore name kind))
    (and (consp pattern)
         (not (at-tagged-p pattern))
         (every (lambda (c)
                  (or (at-tagged-p c)
                      (and (pat-var-p (second c)) (occurs-symbol-p (second c) pattern))))
                conditions))))

(defun add-formation (formations e)
  "FORMATIONS with formation entry E filed under its kind and head."
  (let* ((kind (entry-kind e))
         (head (formation-head (second (third (entry-payload e)))))
         (by-head (alist-get formations kind)))
    (alist-put formations kind
               (alist-put by-head head (append (alist-get by-head head)
                                              (list (cons e (structural-formation-p e))))))))

(defun extend-vocabulary (v e)
  "V with the vocabulary entry E added."
  (let ((kind (entry-kind e)) (payload (entry-payload e)))
    (flet ((add (when-kind old item)
             (if (eq kind when-kind) (append old (list item)) old)))
      (make-vocabulary
       :atoms (add 'atomic-wff-symbol (vocabulary-atoms v) payload)
       :variables (add 'variable-symbol (vocabulary-variables v) payload)
       :schemas (add 'predicate-schema-symbol (vocabulary-schemas v) payload)
       :abbreviations (if (eq kind 'abbreviation)
                          (destructuring-bind ((head . parameters) body) payload
                            (append (vocabulary-abbreviations v) (list (list* head parameters body))))
                          (vocabulary-abbreviations v))
       :formations (if (member kind '(wff? term? var?) :test #'eq)
                       (add-formation (vocabulary-formations v) e)
                       (vocabulary-formations v))
       :plain-p (and (vocabulary-plain-p v)
                     (or (not (member kind '(wff? term? var?) :test #'eq)) (not (some-leaf #'at-symbol-p payload))))
       :latest e))))

(defun formations-for (kind expr ledger)
  "The formation entries of KIND that could match EXPR, as (ENTRY .
STRUCTURAL-P)."
  (let ((by-head (alist-get (vocabulary-formations (ledger-vocabulary ledger)) kind))
        (head (formation-head expr)))
    (if (and head (null (alist-get by-head nil)))
        (alist-get by-head head)
        (append (and head (alist-get by-head head)) (alist-get by-head nil)))))

;;; --- Questions about symbols --------------------------------------------------

(defun sigma-variable-symbols (ledger)
  "Declared variable symbols."
  (vocabulary-variables (ledger-vocabulary ledger)))

(defun atomic-wff-symbol-p (x ledger)
  "True iff X is a declared atomic-wff symbol."
  (member x (vocabulary-atoms (ledger-vocabulary ledger)) :test #'eq))

(defun predicate-schema-arity (x ledger)
  "ARITY if X is a declared predicate schema symbol, else NIL."
  (and (symbolp x)
       (second (assoc x (vocabulary-schemas (ledger-vocabulary ledger)) :test #'eq))))

(defun variable-p (x ledger)
  "True iff X is a declared variable symbol, or one of the kernel's fresh
variables %0, %1, ... (debruijn.lisp), which are variables of every ledger."
  (or (member x (vocabulary-variables (ledger-vocabulary ledger)) :test #'eq)
      (fresh-var-name-p x)))

(defun abbreviation-head-p (sym ledger)
  "T iff SYM is the head of one of LEDGER's abbreviations."
  (and sym (assoc sym (vocabulary-abbreviations (ledger-vocabulary ledger)) :test #'eq) t))

(defun formation-constant-p (sym ledger)
  "T iff SYM is part of the language: it occurs in the pattern of a
formation rule, as ZERO, S and + do in Peano arithmetic. Were such a
symbol declared a variable as well, Gen and III.1 would apply to it, and
P1 would yield forall zero. S x /= zero, hence S x /= S x."
  (loop for (nil . by-head) in (vocabulary-formations (ledger-vocabulary ledger))
          thereis (loop for (nil . entries) in by-head
                          thereis (some (lambda (f)
                                          (occurs-symbol-p sym (second (third (entry-payload (car f))))))
                                        entries))))

;;; --- Names with a fixed meaning -------------------------------------------------

(declaim (inline binder-heads))
(defun binder-heads ()
  "Heads that bind a variable over a body: (.forall x A) and the term
(.iota x A), \"the x such that A\". The binder machinery does not care
whether the expression is a wff or a term. .EXISTS and .EXISTS1 are
abbreviations, expanded before the kernel sees them."
  '(.forall .iota))

(defun pat-var-p (x)
  "T iff X is a pattern variable (a symbol named ?...)."
  (and (symbolp x)
       (> (length (symbol-name x)) 1)
       (char= (char (symbol-name x) 0) #\?)))

(defun at-symbol-p (sym)
  "T iff SYM is a meta-form's name (a symbol named @...)."
  (and (symbolp sym)
       (> (length (symbol-name sym)) 1)
       (char= (char (symbol-name sym) 0) #\@)))

(defun at-tagged-p (form)
  "T iff FORM is a meta-form, (@name ...)."
  (and (consp form) (at-symbol-p (car form))))

(defun reserved-head-symbol-p (sym)
  "True iff SYM is a head with fixed meaning to the kernel."
  (or (member sym '(:=> .to .eq .neg) :test #'eq)
      (member sym (binder-heads) :test #'eq)))

(defun fresh-symbol-name-p (sym ledger)
  "T iff SYM may be declared. Atomic wffs, variables, predicate schemas,
abbreviations and the constants of the language share one pool of names.
NIL ends every list, and keywords and +FAIL+ are the kernel's own markers."
  (and sym
       (symbolp sym)
       (not (member sym '(t +fail+) :test #'eq))
       (not (keywordp sym))
       (not (pat-var-p sym))
       (not (at-symbol-p sym))
       (not (reserved-head-symbol-p sym))
       (not (variable-p sym ledger))
       (not (atomic-wff-symbol-p sym ledger))
       (not (predicate-schema-arity sym ledger))
       (not (abbreviation-head-p sym ledger))
       (not (formation-constant-p sym ledger))))

(defun unused-symbol-p (sym ledger)
  "T iff SYM may be declared and occurs in no entry of LEDGER: what the
head of a new abbreviation must satisfy."
  (and (fresh-symbol-name-p sym ledger)
       (notany (lambda (e) (occurs-symbol-p sym (entry-payload e))) (ledger-entries ledger))))

;;; --- Declaring symbols ------------------------------------------------------------
;;;
;;; Introducing an unused name proves nothing about existing vocabulary, so
;;; the only condition is that it is fresh.

(defun declare-symbol (ledger kind sym payload)
  "LEDGER with fresh SYM declared as KIND; signals an error if not fresh."
  (unless (fresh-symbol-name-p sym ledger)
    (error "~S cannot be declared as ~(~A~): it is already in use, or reserved ~
            by the kernel." sym kind))
  (ledger-append ledger kind payload (list :declared)))

(defun declare-atomic-wff-symbol (ledger sym)
  "LEDGER with fresh SYM declared as an atomic-wff symbol."
  (declare-symbol ledger 'atomic-wff-symbol sym sym))

(defun declare-variable-symbol (ledger sym)
  "LEDGER with fresh SYM declared as a variable symbol."
  (declare-symbol ledger 'variable-symbol sym sym))

(defun declare-predicate-schema-symbol (ledger sym arity)
  "LEDGER with fresh SYM declared as a predicate schema of positive ARITY."
  (unless (typep arity '(integer 1))
    (error "~S cannot be declared as a predicate schema: its arity ~S is not ~
            a positive integer." sym arity))
  (declare-symbol ledger 'predicate-schema-symbol sym (list sym arity)))
