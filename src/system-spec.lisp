;;;; system-spec.lisp -- defining a logic from a .system file
;;;; Part of the ledger-kernel system (see ledger-kernel.asd).

(in-package :ledger-kernel)

;;; A .system file lists the primitive vocabulary, formation rules,
;;; axioms and inference rules of a logic. Its directives are:
;;;   (:atomic-wff-symbols SYM...)
;;;   (:variable-symbols SYM...)
;;;   (:term-formation NAME CONDITIONS RESULT-PATTERN)
;;;   (:wff-formation   NAME CONDITIONS RESULT-PATTERN)
;;;   (:axiom NAME CONDITIONS (EXTRA-PARAM-PATTERNS CONCLUSION-PATTERN))
;;;   (:irule NAME CONDITIONS (PREMISE-PATTERNS EXTRA-PARAM-PATTERNS
;;;                            :=> CONCLUSION-PATTERN))
;;;   (:abbreviation (HEAD ?PARAMETER...) BODY)  -- see abbreviation.lisp
;;;   (:meta-theorem deduction CLAUSE...)   -- see meta-theorem.lisp
;;;   (:meta-predicate @NAME ?ARG...)       -- see below
;;;   (:meta-constructor @NAME ?ARG...)
;;;
;;; Side conditions. The kernel computes a fixed catalog of meta-forms
;;; (KERNEL-META-CATALOG in meta.lisp): meta-predicates such as
;;; (@not-free-in? ?x ?A), checked as side conditions, and the
;;; meta-constructor (@subst ?x ?t ?A), A[t/x], evaluated inside a pattern.
;;; A system says which of them its side conditions are written with, by
;;; declaring each before its first use, e.g.
;;;   (:meta-predicate @not-free-in? ?x ?A)
;;;   (:meta-constructor @subst ?x ?t ?A)
;;; A rule, abbreviation or meta-theorem clause using an @-form its system
;;; has not declared, or with the wrong number of arguments, is refused.
;;; A system without a declaration simply cannot use that side condition,
;;; as a system without (:meta-theorem deduction ...) cannot use the
;;; Deduction Theorem. (@vdash ...) is not a meta-form but the notation of
;;; the deduction clauses themselves. A new meta-form still needs new Lisp
;;; code in the catalog.
;;;
;;; Trust: unlike .ledger theorems, .system entries are :PRIMITIVE,
;;; admitted by fiat with nothing to check them against. Loading one is
;;; an act of trust in its author (an inconsistent axiom set cannot be
;;; detected from inside). BOOTSTRAP-KERNEL-FROM-SPEC is the only code
;;; that creates :PRIMITIVE entries, and everything derived on top is
;;; still fully checked.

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
  (labels ((ok (x in-scope)
             (cond
               ((eq x var) in-scope)
               ((atom x) t)
               ((and (named-binder-p x) (eq (second x) var))
                (ok (third x) t))
               ((and (member (car x) '(@subst @substitutes?)) (consp (cdr x))
                     (eq (second x) var))
                (every (lambda (a) (ok a in-scope)) (cddr x)))
               (t (and (ok (car x) in-scope) (ok (cdr x) in-scope))))))
    (ok form nil)))

(defun rule-binder-renaming (conditions form)
  "Alist ?x -> ?BVn for the pattern variables of FORM that are only ever
used as bound variables (ONLY-BOUND-IN-FORM-P), numbered in order of
first appearance as a binder's variable, walking FORM then CONDITIONS."
  (let ((map nil) (n 0))
    (labels ((walk (x)
               (when (consp x)
                 (when (and (named-binder-p x) (pat-var-p (second x))
                            (not (assoc (second x) map :test #'eq))
                            (only-bound-in-form-p (second x) form))
                   (push (cons (second x) (bound-pattern-variable (incf n))) map))
                 (walk (car x))
                 (walk (cdr x)))))
      (walk form)
      (walk conditions))
    (nreverse map)))

(defun canonicalize-rule-binders (name conditions form)
  "(VALUES conditions form map): CONDITIONS and FORM with their bound
pattern variables renamed ?BV1, ?BV2, ... (RULE-BINDER-RENAMING), all at
once. Signals an error if the rule already uses a ?BVn name for
something else, since the renaming would then merge two variables."
  (let ((map (rule-binder-renaming conditions form)))
    (labels ((clash (x)
               (cond ((consp x) (or (clash (car x)) (clash (cdr x))))
                     (t (and (bound-pattern-variable-name-p x)
                             (not (assoc x map :test #'eq))
                             (rassoc x map :test #'eq))))))
      (when (or (clash conditions) (clash form))
        (error "BOOTSTRAP-KERNEL-FROM-SPEC: rule ~S uses a ?BVn pattern ~
                variable of its own; rename it." name)))
    (values (sublis map conditions) (sublis map form) map)))

;;; --- Declared meta-forms ------------------------------------------------

(defun declared-meta-form (name role ledger)
  "The payload (NAME ?ARG...) of LEDGER's declaration of meta-form NAME
in ROLE (:PREDICATE or :CONSTRUCTOR), or NIL."
  (let ((e (find name (entries-of-kind (if (eq role :predicate) 'meta-predicate 'meta-constructor)
                                       ledger)
                 :key (lambda (e) (car (entry-payload e))))))
    (and e (entry-payload e))))

(defun check-meta-form-declaration (role name params ledger)
  "Signal an error unless (:meta-predicate/:meta-constructor NAME . PARAMS)
may be admitted to LEDGER."
  (flet ((fail (fmt &rest args)
           (error "BOOTSTRAP-KERNEL-FROM-SPEC: (~(~S~) ~S ...): ~?"
                  (if (eq role :predicate) :meta-predicate :meta-constructor) name fmt args)))
    (let ((known (assoc name (kernel-meta-catalog) :test #'eq)))
      (unless (and known (eq (second known) role))
        (fail "the kernel has no ~(~A~) of that name (it has ~{~S~^, ~})."
              role (loop for (n r) in (kernel-meta-catalog) when (eq r role) collect n)))
      (unless (and (every #'pat-var-p params)
                   (= (length params) (length (remove-duplicates params))))
        (fail "the arguments must be distinct pattern variables."))
      (unless (= (length params) (third known))
        (fail "it takes ~D argument~:P, not ~D." (third known) (length params)))
      (when (or (declared-meta-form name :predicate ledger)
                (declared-meta-form name :constructor ledger))
        (fail "already declared.")))))

(defun check-meta-forms-declared (what conditions forms ledger)
  "Signal an error unless every @-form in CONDITIONS (as side conditions)
and FORMS (inside patterns, templates or bodies) is declared in LEDGER,
with its arity. WHAT names the directive, for the message."
  (labels ((need (name role nargs)
             (let ((decl (declared-meta-form name role ledger)))
               (cond
                 ((null decl)
                  (error "BOOTSTRAP-KERNEL-FROM-SPEC: ~A uses ~S, which this system ~
                          does not declare; add (~(~S~) ~S ...) before it."
                         what name (if (eq role :predicate) :meta-predicate :meta-constructor) name))
                 ((/= nargs (length (cdr decl)))
                  (error "BOOTSTRAP-KERNEL-FROM-SPEC: ~A applies ~S to ~D argument~:P; ~
                          it is declared with ~D."
                         what name nargs (length (cdr decl)))))))
           (walk (x)
             ;; Inside a pattern every @-form is a constructor, except the
             ;; deduction clauses' own (@vdash H A).
             (when (consp x)
               (when (and (at-tagged-p x) (not (eq (car x) '@vdash)))
                 (need (car x) :constructor (length (cdr x))))
               (walk (car x))
               (walk (cdr x)))))
    (dolist (c conditions)
      (cond ((at-tagged-p c)
             (need (car c) :predicate (length (cdr c)))
             (walk (cdr c)))
            (t (walk c))))
    (dolist (f forms) (walk f))))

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
    (error "BOOTSTRAP-KERNEL-FROM-SPEC: ~S cannot be declared as ~(~A~); it ~
            already has another role in this ledger." sym kind)))

(defun check-formation-symbols (name result-pattern ledger)
  "Signal an error if the formation rule NAME gives a place in the
language to a symbol that LEDGER has as a variable or an abbreviation. An
atomic wff is let through: A-H are seeded by default, a theory may well
call a constant E, and a citation that instantiates it is re-verified."
  (labels ((walk (x)
             (cond ((consp x) (walk (car x)) (walk (cdr x)))
                   ((and x (symbolp x)
                         (or (variable-p x ledger) (abbreviation-head-p x ledger)))
                    (error "BOOTSTRAP-KERNEL-FROM-SPEC: the formation rule ~S uses ~S, ~
                            which is already a variable or an abbreviation."
                           name x)))))
    (walk (second result-pattern))))

(defun bootstrap-kernel-from-spec (spec &key (atomic-symbols '(A B C D E F G H))
                                              (variables '(v0 v1 v2 v3 v4 v5))
                                              (ledger nil)
                                              (origin-note nil))
  "Admit SPEC's directives as :PRIMITIVE entries onto LEDGER, or, when
LEDGER is NIL, onto an empty ledger seeded with ATOMIC-SYMBOLS and
VARIABLES. Passing LEDGER chains .system files (e.g. base logic, then
arithmetic). ORIGIN-NOTE is stored as (:PRIMITIVE . ORIGIN-NOTE); only
LEDGER-COMMANDS reads it, to recognize function definitions."
  (labels ((admit (ledger kind payload &optional source-names written)
             "The only way to create a :PRIMITIVE entry; private to this function."
             (ledger-append ledger kind payload
                            (list* :primitive
                                   (append origin-note
                                           (and source-names (list :source-names source-names))
                                           (and written (list :written written))))))
           (admit-rule (ledger kind name conditions form &optional (template nil template-p))
             "Admit a rule with abbreviations expanded (abbreviation.lisp) and
its bound pattern variables made canonical. The ORIGIN keeps the rule as
written, under :WRITTEN, for display. TEMPLATE, a Deduction Theorem
case's proof template, is expanded and renamed together with the rule
and stored as the payload's fourth element."
             (destructuring-bind (ec ef et)
                 (expand-abbreviations (list conditions form template) ledger :pattern t)
               (check-meta-forms-declared (format nil "~(~A~) ~S" kind name) ec (list ef et) ledger)
               (multiple-value-bind (c f map) (canonicalize-rule-binders name ec ef)
                 (admit ledger kind (if template-p
                                        (list name c f (sublis map et))
                                        (list name c f))
                        map
                        (and (not (equal (list ec ef) (list conditions form)))
                             (list conditions form))))))
           (admit-abbreviation (ledger head-pattern body)
             "Admit an abbreviation with its body already expanded into
primitive symbols, so that every binder in it is a kernel binder (a body
may use .EXISTS, itself an abbreviation). The ORIGIN keeps it as written."
             (let ((expanded (expand-abbreviations body ledger :pattern t)))
               (check-abbreviation-declaration head-pattern expanded ledger)
               (check-meta-forms-declared (format nil "the abbreviation ~S" head-pattern)
                                          nil (list expanded) ledger)
               (admit ledger 'abbreviation (list head-pattern expanded) nil
                      (and (not (equal expanded body)) (list head-pattern body)))))
           (admit-formation (ledger kind name conditions result-pattern)
             (check-formation-symbols name result-pattern ledger)
             (admit-rule ledger kind name conditions result-pattern))
           (admit-each (ledger kind syms)
             (dolist (sym syms ledger)
               (check-vocabulary-symbol kind sym ledger)
               (setf ledger (admit ledger kind sym)))))
    (let ((ledger (or ledger
                       (admit-each (admit-each (empty-ledger) 'atomic-wff-symbol atomic-symbols)
                                   'variable-symbol variables))))
      (dolist (cmd spec ledger)
        (setf ledger
              (case (car cmd)
                (:atomic-wff-symbols (admit-each ledger 'atomic-wff-symbol (cdr cmd)))
                (:variable-symbols (admit-each ledger 'variable-symbol (cdr cmd)))
                (:term-formation (destructuring-bind (name conditions result-pattern) (cdr cmd)
                                    (admit-formation ledger 'term? name conditions result-pattern)))
                (:wff-formation (destructuring-bind (name conditions result-pattern) (cdr cmd)
                                   (admit-formation ledger 'wff? name conditions result-pattern)))
                (:axiom (destructuring-bind (name conditions form) (cdr cmd)
                          (admit-rule ledger 'axiom name conditions form)))
                (:irule (destructuring-bind (name conditions form) (cdr cmd)
                          (admit-rule ledger 'irule name conditions form)))
                (:abbreviation (destructuring-bind (head-pattern body) (cdr cmd)
                                 (admit-abbreviation ledger head-pattern body)))
                (:meta-theorem (admit-meta-theorem ledger (cdr cmd) #'admit #'admit-rule))
                ((:meta-predicate :meta-constructor)
                 (destructuring-bind (name . params) (cdr cmd)
                   (let ((role (if (eq (car cmd) :meta-predicate) :predicate :constructor)))
                     (check-meta-form-declaration role name params ledger)
                     (admit ledger (if (eq role :predicate) 'meta-predicate 'meta-constructor)
                            (cons name params)))))
                (t (error "BOOTSTRAP-KERNEL-FROM-SPEC: unknown system-spec command ~S" cmd))))))))

(defun read-system-spec-from-file (path)
  "The directives in PATH, read as data only (READ-FORMS-FROM-FILE)."
  (read-forms-from-file path))

(defun bootstrap-kernel-from-spec-file (path &key (atomic-symbols '(A B C D E F G H))
                                                   (variables '(v0 v1 v2 v3 v4 v5))
                                                   (ledger nil))
  "Read the .system file PATH and admit it with BOOTSTRAP-KERNEL-FROM-SPEC."
  (bootstrap-kernel-from-spec (read-system-spec-from-file path)
                               :atomic-symbols atomic-symbols :variables variables :ledger ledger))

;;; --- (:meta-theorem deduction ...) ------------------------------------

(defun vdash-pattern-p (x)
  "T iff X has the shape (@VDASH H A)."
  (and (consp x) (eq (car x) '@vdash) (= (length x) 3)))

(defun admit-meta-theorem (ledger args admit admit-rule)
  "Admit the clauses of (:meta-theorem NAME CLAUSE...) with the ADMIT and
ADMIT-RULE closures of BOOTSTRAP-KERNEL-FROM-SPEC. Only DEDUCTION is
known; its clauses are (:discharge (@vdash ?H ?A) FORMULA) and
(:case NAME CONDITIONS (PREMISES EXTRAS :=> (@vdash ?H ?C)) [(:proof LINES)]),
every premise a (@vdash ...) pattern too; LINES is the case's proof
template (meta-theorem.lisp). Several directives may add cases;
the discharge form is declared once."
  (destructuring-bind (name . clauses) args
    (unless (eq name 'deduction)
      (error "BOOTSTRAP-KERNEL-FROM-SPEC: unknown meta-theorem ~S (known: DEDUCTION)." name))
    (dolist (clause clauses ledger)
      (setf ledger
            (case (car clause)
              (:discharge
               (destructuring-bind (vdash formula) (cdr clause)
                 (unless (and (vdash-pattern-p vdash)
                              (pat-var-p (second vdash)) (pat-var-p (third vdash)))
                   (error "BOOTSTRAP-KERNEL-FROM-SPEC: :DISCHARGE needs (@vdash ?H ?A), got ~S." vdash))
                 (when (deduction-discharge-entry ledger)
                   (error "BOOTSTRAP-KERNEL-FROM-SPEC: the Deduction Theorem's :DISCHARGE ~
                           is already declared."))
                 (let ((expanded (expand-abbreviations formula ledger :pattern t)))
                   (check-meta-forms-declared "the Deduction Theorem's :DISCHARGE"
                                              nil (list expanded) ledger)
                   (funcall admit ledger 'deduction-discharge (list vdash expanded)))))
              (:case
               (destructuring-bind (case-name conditions form &optional proof-clause) (cdr clause)
                 (unless (and (= (length form) 4) (eq (third form) :=>)
                              (listp (first form)) (every #'vdash-pattern-p (first form))
                              (listp (second form))
                              (vdash-pattern-p (fourth form)))
                   (error "BOOTSTRAP-KERNEL-FROM-SPEC: deduction case ~S must have the form ~
                           ((@vdash ...)... EXTRAS :=> (@vdash ...)), got ~S." case-name form))
                 (when proof-clause
                   (unless (and (consp proof-clause) (eq (car proof-clause) :proof)
                                (consp (second proof-clause)) (null (cddr proof-clause)))
                     (error "BOOTSTRAP-KERNEL-FROM-SPEC: deduction case ~S: expected ~
                             (:proof (LINE...)), got ~S." case-name proof-clause)))
                 (if proof-clause
                     (funcall admit-rule ledger 'deduction-case case-name conditions form
                              (second proof-clause))
                     (funcall admit-rule ledger 'deduction-case case-name conditions form))))
              (t (error "BOOTSTRAP-KERNEL-FROM-SPEC: unknown meta-theorem clause ~S." clause)))))))
