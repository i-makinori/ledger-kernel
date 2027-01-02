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
;;; A rule or abbreviation using an @-form its system has not
;;; declared, or with the wrong number of arguments, is refused. A system
;;; without a declaration simply cannot use that side condition. A new
;;; meta-form still needs new Lisp code in the catalog.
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

(defun normalize-rule (what name conditions form ledger)
  "(VALUES conditions form map) of the rule NAME with abbreviations expanded
(abbreviation.lisp) and its bound pattern variables made canonical, as MAP
says. Signals an error, about WHAT, if it uses an undeclared meta-form."
  (destructuring-bind (conditions form)
      (expand-abbreviations (list conditions form) ledger :pattern t)
    (check-meta-forms-declared (format nil "~A ~S" what name) conditions (list form) ledger)
    (canonicalize-rule-binders name conditions form)))

(defun admit-rule (ledger kind note name conditions form)
  "Admit a rule (NORMALIZE-RULE)."
  (multiple-value-bind (c f map)
      (normalize-rule (string-downcase kind) name conditions form ledger)
    (let ((written (sublis map (list conditions form))))
      (admit-primitive ledger kind (list name c f) note
                       :source-names map
                       :written (and (not (equal (list c f) written)) (list conditions form))))))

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
