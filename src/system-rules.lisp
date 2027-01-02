;;;; system-rules.lisp -- what a rule of a .system file must satisfy

(in-package :ledger-kernel)

;;; --- Bound pattern variables in canonical form ------------------------
;;;
;;; A rule's pattern variables are local to the rule, so renaming them
;;; changes nothing. Those that appear as the variable of a binder, e.g.
;;; ?X and ?U in
;;;   (.to (.exists1 ?x ?A) (.exists ?x (.and ?A (.forall ?u ...))))
;;; are renamed ?BV1, ?BV2, ... ("bound variable 1, 2, ...") in the order
;;; in which they first appear as a binder's variable, walking the rule's
;;; FORM and then its CONDITIONS. The renaming is per rule and applied to
;;; the whole rule at once (form, conditions, extra parameters). Other
;;; pattern variables (?A, ?t, ?w, ...) keep their names, as the free
;;; variables and atoms of a theorem do. The names as written are kept in
;;; the entry's ORIGIN under :SOURCE-NAMES. The Web UI shows ?BV1 as ?bV₁
;;; (upper or lower case is not distinguished by the Lisp reader).

;;; Only a variable that is used as a bound variable and nothing else is
;;; renamed. Its occurrences in FORM must all be within its own scope:
;;; the binder's variable slot, the binder's body, or the variable slot of
;;; a substitution (@subst x t A) or (@substitutes? x t A B), the notation
;;; A[t/x], which itself binds x in A. A variable that also occurs
;;; elsewhere -- Gen's ?x, which is the extra argument naming the
;;; variable to generalize; P3's and III.3's ?x, also extra arguments --
;;; is a free variable of the rule as well, and keeps its name: calling it
;;; ?BVn would put a bound-variable name outside any binder. Side
;;; conditions such as (var? ?x) are statements about the rule's
;;; variables, not occurrences in a formula, and do not count.

(defun only-bound-in-form-p (var form)
  "T iff every occurrence of pattern variable VAR in FORM is within its own
scope (see above)."
  (cond
    ((eq form var) nil)
    ((atom form) t)
    ((and (named-binder-p form) (eq (second form) var)) t)
    ((and (member (car form) '(@subst @substitutes?)) (consp (cdr form)) (eq (second form) var))
     (only-bound-in-form-p var (cddr form)))
    (t (and (only-bound-in-form-p var (car form)) (only-bound-in-form-p var (cdr form))))))

(defun rule-binder-renaming (conditions form)
  "Alist ?x -> ?BVn for the pattern variables of FORM that are only ever
used as bound variables, numbered in order of first appearance as a
binder's variable, walking FORM then CONDITIONS."
  (let ((bound (fold-conses (lambda (acc x)
                              (if (and (pattern-binder-p x) (only-bound-in-form-p (second x) form))
                                  (adjoin (second x) acc :test #'eq)
                                  acc))
                            nil (cons form conditions))))
    (loop for var in (reverse bound) for n from 1
          collect (cons var (bound-pattern-variable n)))))

(defun canonicalize-rule-binders (name conditions form)
  "(VALUES conditions form map): CONDITIONS and FORM with their bound
pattern variables renamed ?BV1, ?BV2, ... (RULE-BINDER-RENAMING), all at
once. Signals an error if the rule already uses a ?BVn name for something
else, since the renaming would then merge two variables."
  (let ((map (rule-binder-renaming conditions form)))
    (when (some-leaf (lambda (x) (and (bound-pattern-variable-name-p x)
                                      (not (assoc x map :test #'eq))
                                      (rassoc x map :test #'eq)))
                     (cons conditions form))
      (error "The rule ~S uses a ?BVn pattern variable of its own; rename it." name))
    (values (sublis map conditions) (sublis map form) map)))

;;; --- Declared meta-forms ------------------------------------------------

(defun meta-form-kind (directive)
  "(VALUES entry-kind table) of :META-PREDICATE or :META-CONSTRUCTOR."
  (if (eq directive :meta-predicate)
      (values 'meta-predicate *meta-predicates*)
      (values 'meta-constructor *meta-constructors*)))

(defun declared-meta-form (name directive ledger)
  "The payload (NAME ?ARG...) of LEDGER's declaration of meta-form NAME by
DIRECTIVE (:META-PREDICATE or :META-CONSTRUCTOR), or NIL."
  (find name (mapcar #'entry-payload (entries-of-kind (meta-form-kind directive) ledger))
        :key #'car))

(defun check-meta-form-declaration (directive name params ledger)
  "Signal an error unless (DIRECTIVE NAME . PARAMS) may be admitted."
  (let* ((table (nth-value 1 (meta-form-kind directive)))
         (known (assoc name table :test #'eq)))
    (flet ((fail (fmt &rest args) (error "(~(~S~) ~S ...): ~?" directive name fmt args)))
      (unless known
        (fail "the kernel has none of that name (it has ~{~S~^, ~})." (mapcar #'car table)))
      (unless (and (every #'pat-var-p params) (distinct-p params))
        (fail "the arguments must be distinct pattern variables."))
      (unless (= (length params) (second known))
        (fail "it takes ~D argument~:P, not ~D." (second known) (length params)))
      (when (declared-meta-form name directive ledger)
        (fail "already declared.")))))

(defun check-meta-forms-declared (what conditions forms ledger)
  "Signal an error unless every @-form in CONDITIONS (as side conditions)
and FORMS (inside patterns, templates or bodies) is declared in LEDGER,
with its arity. WHAT names the directive, for the message."
  (flet ((need (form directive)
           (let ((declared (declared-meta-form (car form) directive ledger)))
             (cond
               ((null declared)
                (error "~A uses ~S, which this system does not declare; add (~(~S~) ~S ...) ~
                        before it." what (car form) directive (car form)))
               ((/= (length form) (length declared))
                (error "~A applies ~S to ~D argument~:P; it is declared with ~D."
                       what (car form) (1- (length form)) (1- (length declared))))))))
    ;; Inside a pattern every @-form is a constructor, except the
    ;; deduction clauses' own (@vdash H A).
    (fold-conses (lambda (acc x)
                   (when (and (at-tagged-p x) (not (eq (car x) '@vdash)))
                     (need x :meta-constructor))
                   acc)
                 nil (list (mapcar #'cdr conditions) forms))
    (dolist (c conditions)
      (when (at-tagged-p c) (need c :meta-predicate)))))

;;; --- One symbol, one role -----------------------------------------------
;;;
;;; A symbol is a variable, an atomic wff, a predicate schema, an
;;; abbreviation or a constant of the language. Declarations in a .ledger
;;; file are checked by FRESH-SYMBOL-NAME-P. A .system file is trusted, but
;;; it may be loaded on top of a .ledger file, which is not: a file that
;;; had declared ZERO a variable, or defined S as a function, would
;;; otherwise change what the axioms of Peano arithmetic say.

(defun check-vocabulary-symbol (kind sym ledger)
  "Signal an error if SYM, about to be admitted as KIND (ATOMIC-WFF-SYMBOL
or VARIABLE-SYMBOL), already has another role in LEDGER. Repeating a
declaration is harmless and allowed."
  (when (or (formation-constant-p sym ledger)
            (abbreviation-head-p sym ledger)
            (predicate-schema-arity sym ledger)
            (if (eq kind 'variable-symbol)
                (atomic-wff-symbol-p sym ledger)
                (variable-p sym ledger)))
    (error "~S cannot be declared as ~(~A~); it already has another role in this ledger."
           sym kind)))

(defun check-formation-symbols (name result-pattern ledger)
  "Signal an error if the formation rule NAME gives a place in the
language to a symbol that LEDGER has as something else. Were S a predicate
schema as well, (S v0) would be both a term and a formula. This includes
the atomic wffs A-H that every ledger starts with."
  (let ((clash (some-leaf (lambda (x)
                            (and x (symbolp x)
                                 (or (variable-p x ledger) (abbreviation-head-p x ledger)
                                     (atomic-wff-symbol-p x ledger)
                                     (predicate-schema-arity x ledger))
                                 x))
                          (second result-pattern))))
    (when clash
      (error "The formation rule ~S uses ~S, which already has another role in this ledger."
             name clash))))
