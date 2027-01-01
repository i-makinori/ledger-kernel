;;;; system-spec.lisp -- defining a logic from a .system file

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
;;; (*META-PREDICATES* and *META-CONSTRUCTORS* in meta.lisp): meta-predicates such as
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
;;; detected from inside). ADMIT-PRIMITIVE is the only code
;;; that creates :PRIMITIVE entries, and everything derived on top is
;;; still fully checked.

(defparameter *seed-atomic-symbols* '(A B C D E F G H)
  "Atomic-wff symbols of a ledger started from a .system file.")
(defparameter *seed-variables* '(v0 v1 v2 v3 v4 v5)
  "Variable symbols of a ledger started from a .system file.")

(defun admit-primitive (ledger kind payload note &key source-names written)
  "The only way to create a :PRIMITIVE entry. NOTE, SOURCE-NAMES (pattern
variables as written) and WRITTEN (the rule as written) go to its ORIGIN."
  (ledger-append ledger kind payload
                 (append '(:primitive) note
                         (and source-names (list :source-names source-names))
                         (and written (list :written written)))))

(defun admit-symbols (ledger kind symbols note)
  "LEDGER with each of SYMBOLS declared as KIND."
  (reduce (lambda (ledger sym)
            (check-vocabulary-symbol kind sym ledger)
            (admit-primitive ledger kind sym note))
          symbols :initial-value ledger))

(defun admit-rule (ledger kind note name conditions form &optional template)
  "Admit a rule with abbreviations expanded (abbreviation.lisp) and its
bound pattern variables made canonical. TEMPLATE, a Deduction Theorem
case's proof template, is treated together with the rule and stored as the
payload's fourth element."
  (destructuring-bind (ec ef et)
      (expand-abbreviations (list conditions form template) ledger :pattern t)
    (check-meta-forms-declared (format nil "~(~A~) ~S" kind name) ec (list ef et) ledger)
    (multiple-value-bind (c f map) (canonicalize-rule-binders name ec ef)
      (admit-primitive ledger kind
                       (list* name c f (and template (list (sublis map et))))
                       note
                       :source-names map
                       :written (and (not (equal (list ec ef) (list conditions form)))
                                     (list conditions form))))))

(defun admit-formation (ledger kind note name conditions result-pattern)
  "Admit a formation rule (ADMIT-RULE)."
  (check-formation-symbols name result-pattern ledger)
  (admit-rule ledger kind note name conditions result-pattern))

(defun admit-abbreviation (ledger note head-pattern body)
  "Admit an abbreviation with its body already expanded into primitive
symbols, so that every binder in it is a kernel binder."
  (let ((expanded (expand-abbreviations body ledger :pattern t)))
    (check-abbreviation-declaration head-pattern expanded ledger)
    (check-meta-forms-declared (format nil "the abbreviation ~S" head-pattern)
                               nil (list expanded) ledger)
    (admit-primitive ledger 'abbreviation (list head-pattern expanded) note
                     :written (and (not (equal expanded body)) (list head-pattern body)))))

(defun admit-meta-form (ledger directive note name &rest params)
  "Admit (:meta-predicate/:meta-constructor NAME . PARAMS)."
  (check-meta-form-declaration directive name params ledger)
  (admit-primitive ledger (meta-form-kind directive) (cons name params) note))

(defun admit-directive (ledger directive note)
  "LEDGER extended by one DIRECTIVE of a .system file."
  (destructuring-bind (op . args) directive
    (case op
      (:atomic-wff-symbols (admit-symbols ledger 'atomic-wff-symbol args note))
      (:variable-symbols (admit-symbols ledger 'variable-symbol args note))
      (:term-formation (apply #'admit-formation ledger 'term? note args))
      (:wff-formation (apply #'admit-formation ledger 'wff? note args))
      (:axiom (destructuring-bind (name conditions form) args
                (admit-rule ledger 'axiom note name conditions form)))
      (:irule (destructuring-bind (name conditions form) args
                (admit-rule ledger 'irule note name conditions form)))
      (:abbreviation (apply #'admit-abbreviation ledger note args))
      (:meta-theorem (apply #'admit-meta-theorem ledger note args))
      ((:meta-predicate :meta-constructor) (apply #'admit-meta-form ledger op note args))
      (t (error "Unknown .system directive ~S." directive)))))

(defun bootstrap-kernel-from-spec (spec &key (atomic-symbols *seed-atomic-symbols*)
                                          (variables *seed-variables*)
                                          (ledger nil)
                                          (origin-note nil))
  "Admit SPEC's directives as :PRIMITIVE entries onto LEDGER, or, when
LEDGER is NIL, onto an empty ledger seeded with ATOMIC-SYMBOLS and
VARIABLES. Passing LEDGER chains .system files. ORIGIN-NOTE marks the
abbreviation of a function definition, for LEDGER-COMMANDS."
  (reduce (lambda (ledger directive) (admit-directive ledger directive origin-note))
          spec
          :initial-value
          (or ledger
              (admit-symbols (admit-symbols (empty-ledger) 'atomic-wff-symbol atomic-symbols nil)
                             'variable-symbol variables nil))))

(defun bootstrap-kernel-from-spec-file (path &rest options)
  "Read the .system file PATH, as data only, and admit it with
BOOTSTRAP-KERNEL-FROM-SPEC and its OPTIONS."
  (apply #'bootstrap-kernel-from-spec (read-system-spec-from-file path) options))

(defun read-system-spec-from-file (path)
  "The directives in PATH (READ-FORMS-FROM-FILE)."
  (read-forms-from-file path))

;;; --- (:meta-theorem deduction ...) ------------------------------------

(defun vdash-pattern-p (x)
  "T iff X has the shape (@VDASH H A)."
  (and (consp x) (eq (car x) '@vdash) (= (length x) 3)))

(defun admit-meta-theorem (ledger note name &rest clauses)
  "Admit the clauses of (:meta-theorem NAME CLAUSE...). Only DEDUCTION is
known. Several directives may add cases; the discharge form is declared
once."
  (unless (eq name 'deduction)
    (error "Unknown meta-theorem ~S (known: DEDUCTION)." name))
  (reduce (lambda (ledger clause)
            (case (car clause)
              (:discharge (apply #'admit-discharge ledger note (cdr clause)))
              (:case (apply #'admit-deduction-case ledger note (cdr clause)))
              (t (error "Unknown meta-theorem clause ~S." clause))))
          clauses :initial-value ledger))

(defun admit-discharge (ledger note vdash formula)
  "Admit (:discharge (@vdash ?H ?A) FORMULA)."
  (unless (and (vdash-pattern-p vdash) (pat-var-p (second vdash)) (pat-var-p (third vdash)))
    (error ":DISCHARGE needs (@vdash ?H ?A), got ~S." vdash))
  (when (deduction-discharge-entry ledger)
    (error "The Deduction Theorem's :DISCHARGE is already declared."))
  (let ((expanded (expand-abbreviations formula ledger :pattern t)))
    (check-meta-forms-declared "the Deduction Theorem's :DISCHARGE" nil (list expanded) ledger)
    (admit-primitive ledger 'deduction-discharge (list vdash expanded) note)))

(defun admit-deduction-case (ledger note name conditions form &optional proof-clause)
  "Admit (:case NAME CONDITIONS (PREMISES EXTRAS :=> (@vdash ?H ?C))
[(:proof LINES)]), every premise a (@vdash ...) pattern too; LINES is the
case's proof template (meta-theorem.lisp)."
  (unless (and (= (length form) 4) (eq (third form) :=>)
               (listp (first form)) (every #'vdash-pattern-p (first form))
               (listp (second form))
               (vdash-pattern-p (fourth form)))
    (error "Deduction case ~S must have the form ((@vdash ...)... EXTRAS :=> (@vdash ...)), ~
            got ~S." name form))
  (when proof-clause
    (unless (and (consp proof-clause) (eq (car proof-clause) :proof)
                 (consp (second proof-clause)) (null (cddr proof-clause)))
      (error "Deduction case ~S: expected (:proof (LINE...)), got ~S." name proof-clause)))
  (admit-rule ledger 'deduction-case note name conditions form (second proof-clause)))
