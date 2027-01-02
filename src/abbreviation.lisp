;;;; abbreviation.lisp -- abbreviations declared by a .system file

(in-package :ledger-kernel)

;;; Only a system's primitive symbols, axioms and rules are trusted. Every
;;; other symbol is an abbreviation that stands for an expression in
;;; earlier symbols, and the kernel only ever sees the expansion:
;;;
;;;   (:abbreviation (.and ?A ?B) (.neg (.to ?A (.neg ?B))))
;;;   (:abbreviation (.le ?s ?t) (.exists ?z (.eq (+ ?s ?z) ?t)))
;;;   (:abbreviation (.exists1 ?x ?A)
;;;     (.exists ?x (.and ?A (.forall ?u (.to (@subst ?x ?u ?A) (.eq ?u ?x))))))
;;;
;;; Written input -- a proof, a formula, a rule's pattern -- is expanded
;;; where it enters the kernel (NAMED->DB, and rule admission in
;;; system-spec.lisp), so (.and A B) and (.neg (.to A (.neg B))) are the
;;; same formula and no FOLD/UNFOLD axiom is needed. A function defined by
;;; description is an abbreviation too, NAME(x) := (.iota y A(x, y))
;;; (function-definition.lisp). Theorems and their citations are
;;; abbreviations of proof figures in the same sense (k-proof.lisp).
;;;
;;; Expansion works on the written form, with named binders:
;;;   - the arguments replace the head's parameters (?A, ?B, ...); a
;;;     parameter in a binder slot, such as .exists1's ?x, takes the
;;;     variable written there, which then binds as the body says;
;;;   - every other binder of the body (?z, ?u above, or a concrete v2 in
;;;     a defining formula) is renamed to a fresh variable first, so it
;;;     can capture nothing in the arguments;
;;;   - (@subst x t A) in the body is then computed, unless it still holds
;;;     pattern variables (inside a rule's pattern, where the matcher
;;;     computes it);
;;;   - the result is expanded again, so a body may use abbreviations
;;;     declared before it. A body cannot use its own head or a later
;;;     one, so expansion terminates.
;;; Fresh variables are %n above every %n in the input (or ?ABBREVn in a
;;; pattern). They only ever occur as bound variables, which NAMED->DB
;;; turns into nameless indices, so which n is chosen never matters.
;;;
;;; The kernel stores the expansion; an entry's ORIGIN keeps the text as
;;; written, and that is what is shown. (Folding an expansion back is
;;; ambiguous: every (.to (.neg A) B) would read as (.or A B).)

(defun rename-body-binders (body parameters fresh)
  "BODY with the variable of every binder that is not one of PARAMETERS
renamed to (FUNCALL FRESH), within its scope."
  (cond
    ((and (named-binder-p body) (not (member (second body) parameters :test #'eq)))
     (let ((new (funcall fresh)))
       (list (first body) new
             (rename-body-binders (substitute-named (second body) new (third body)) parameters fresh))))
    ((named-binder-p body)
     (list (first body) (second body) (rename-body-binders (third body) parameters fresh)))
    ((consp body) (cons (rename-body-binders (car body) parameters fresh)
                        (rename-body-binders (cdr body) parameters fresh)))
    (t body)))

(defun compute-substitutions (x)
  "X with each (@subst v t A) whose arguments hold no pattern variable
replaced by A with t for the free occurrences of v (innermost first)."
  (cond
    ((atom x) x)
    (t (let ((x (cons (compute-substitutions (car x)) (compute-substitutions (cdr x)))))
         (if (and (eq (car x) '@subst) (= (length x) 4)
                  (not (some-leaf #'pat-var-p (cdr x))))
             (destructuring-bind (v term a) (cdr x)
               (substitute-named v term a))
             x)))))

(defun expand-abbreviations (x ledger &key pattern)
  "X, written with named binders, with every abbreviation expanded (see
above). PATTERN true means X is a rule's pattern: fresh variables are
then pattern variables ?ABBREVn."
  (let ((table (vocabulary-abbreviations (ledger-vocabulary ledger))))
    (if (null table)
        x
        ;; Fresh means above every name of that kind in X and in every
        ;; stored body: a body is stored expanded, so it may already hold
        ;; ?ABBREVn (or %n) binders of its own, and renaming one binder to
        ;; a name another binder of the same body uses would capture.
        (let ((counter (if pattern
                           (next-number "?ABBREV" (list x table))
                           (next-fresh-index x table))))
          (labels ((fresh ()
                     (prog1 (if pattern
                                (intern (format nil "?ABBREV~D" counter) :ledger-kernel)
                                (fresh-var counter))
                       (incf counter)))
                   (expand (x) (map-list-parts #'expand #'end x))
                   (end (x)
                     (let ((def (and (consp x) (symbolp (car x))
                                     (assoc (car x) table :test #'eq))))
                       (cond
                         ((and def (proper-list-p (cdr x)) (= (length (cdr x)) (length (second def))))
                          (destructuring-bind (parameters . body) (cdr def)
                            (let* ((args (mapcar #'expand (cdr x)))
                                   (body (rename-body-binders body parameters #'fresh))
                                   (body (sublis (mapcar #'cons parameters args) body)))
                              (values (expand (compute-substitutions body)) t))))
                         ((atom x) (values x t))))))
            (expand x))))))

(defun check-abbreviation-declaration (head-pattern body ledger)
  "Signal an error unless (:abbreviation HEAD-PATTERN BODY) is admissible:
the head a symbol the ledger has never used, applied to distinct pattern
variables; the body's other pattern variables only bound in it; and every
abbreviation it uses declared before it."
  (flet ((fail (fmt &rest args)
           (error "(:abbreviation ~S ...): ~?" head-pattern fmt args)))
    (unless (and (consp head-pattern) (symbolp (car head-pattern)) (listp (cdr head-pattern)))
      (fail "the head must be (SYMBOL ?PARAMETER...)."))
    (destructuring-bind (head . parameters) head-pattern
      (unless (unused-symbol-p head ledger)
        (fail "~S is not a fresh symbol." head))
      (unless (and (every #'pat-var-p parameters) (distinct-p parameters))
        (fail "the parameters must be distinct pattern variables."))
      (let ((bound (binder-variables body)))
        (dolist (v (distinct-leaves #'pat-var-p body))
          (unless (or (member v parameters) (member v bound))
            (fail "~S in the body is neither a parameter nor bound there." v))))
      (when (fold-conses (lambda (found x) (or found (eq (car x) head))) nil body)
        (fail "the body uses ~S itself." head)))))
