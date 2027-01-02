;;;; function-definition.lisp -- DEFINE-FUNCTION-BY-DESCRIPTION

(in-package :ledger-kernel)

;;; Definition by description. Given ledger theorems
;;;   EXISTENCE:   forall x1..xn. exists y. A(x1,...,xn,y)
;;;   UNIQUENESS:  forall x1..xn. forall y. forall y2.
;;;                  (A(...,y) -> (A(...,y2) -> y=y2))
;;; this admits a new n-ary function symbol NAME as an ABBREVIATION
;;; (abbreviation.lisp):
;;;   NAME(x1,...,xn)  :=  (.iota y A(x1,...,xn,y))      "the y such that A"
;;; and the theorem NAME-DEF, A(x1,...,xn, NAME(x1,...,xn)), proved by the
;;; axiom IOTA from the two theorems. Nothing is added as an axiom: NAME is
;;; expanded before the kernel sees it, and NAME-DEF is an ordinary checked
;;; theorem (cite it with :inst to use it at other arguments).

;;; Checked beforehand (CHECK-DEFINITION-SHAPE), so that the abbreviation
;;; means what it says:
;;;   - NAME is a symbol the ledger has never used, so it gets one meaning.
;;;   - The free variables of A are among X1..Xn, Y: NAME(x) is a term in
;;;     x alone. (A free parameter z would leave z free in NAME's
;;;     expansion, behind the reader's back.)
;;;   - X1..Xn, Y, Y2 are distinct declared variables, Y2 does not occur
;;;     in A, and none of them is the variable of a binder inside A, so
;;;     the plain renamings below (Y to Y2, Xi to ?Xi) change exactly the
;;;     free occurrences and capture nothing.

(defun check-definition-shape (ledger name arg-vars y-var y2-var a-formula)
  "Signal an error unless NAME, ARG-VARS, Y-VAR, Y2-VAR and A-FORMULA meet
the conditions above."
  (flet ((fail (fmt &rest args)
           (error "DEFINE-FUNCTION-BY-DESCRIPTION: ~?" fmt args)))
    (unless (unused-symbol-p name ledger)
      (fail "~S is not a fresh symbol (already used in the ledger, or ~
             reserved); a second definition of a symbol is refused." name))
    (unless (listp arg-vars)
      (fail "ARG-VARS ~S is not a list." arg-vars))
    (let ((all (append arg-vars (list y-var y2-var))))
      (unless (distinct-variables-p all ledger)
        (fail "ARG-VARS, Y-VAR and Y2-VAR ~S must be distinct declared variables." all))
      (unless (judgement? 'wff? a-formula ledger)
        (fail "A-FORMULA ~S is not a well-formed formula." a-formula))
      (let ((extra (set-difference (free-vars (named->db a-formula ledger) ledger)
                                   (cons y-var arg-vars) :test #'eq)))
        (when extra
          (fail "A-FORMULA has free variables ~S that are neither arguments ~
                 nor Y-VAR; NAME could not depend on them." extra)))
      (when (occurs-symbol-p y2-var a-formula)
        (fail "Y2-VAR ~S occurs in A-FORMULA." y2-var))
      (let ((clash (intersection (binder-variables a-formula) all :test #'eq)))
        (when clash
          (fail "A-FORMULA binds ~S, which is also an argument, Y-VAR or ~
                 Y2-VAR; rename the bound variable." clash))))))

(defun forall-prefix (vars body)
  "(.forall v1 (.forall v2 ... BODY))."
  (if (null vars) body (list '.forall (car vars) (forall-prefix (cdr vars) body))))

(defun strip-foralls-proof (start formula vars cited)
  "Lines numbered from START that take FORMULA = forall VARS. B (proved at
line CITED) to B by III.1 with each variable itself and MP. Returns
(VALUES lines last-line-number)."
  (if (null vars)
      (values nil cited)
      (let ((body (third formula)))
        (multiple-value-bind (lines last)
            (strip-foralls-proof (+ start 2) body (rest vars) (1+ start))
          (values (list* (list start (list '.to formula body) :axiom (list 'III.1 (first vars)))
                         (list (1+ start) body :ir (list 'MP start cited))
                         lines)
                  last)))))

(defun definition-proof (arg-vars existence existence-name uniqueness uniqueness-name conclusion)
  "The proof of NAME-DEF, CONCLUSION: strip the foralls of ARG-VARS off the
theorems forall ARG-VARS. EXISTENCE and forall ARG-VARS. UNIQUENESS, then
detach both from the axiom IOTA."
  (let ((closed-existence (forall-prefix arg-vars existence))
        (closed-uniqueness (forall-prefix arg-vars uniqueness)))
    (multiple-value-bind (existence-lines existence-at)
        (strip-foralls-proof 2 closed-existence arg-vars 0)
      (multiple-value-bind (uniqueness-lines uniqueness-at)
          (strip-foralls-proof (+ 2 (length existence-lines)) closed-uniqueness arg-vars 1)
        (let ((n (+ 2 (length existence-lines) (length uniqueness-lines)))
              (rest (list '.to uniqueness conclusion)))
          (append (list (list 0 closed-existence :th (list existence-name))
                        (list 1 closed-uniqueness :th (list uniqueness-name)))
                  existence-lines uniqueness-lines
                  (list (list n (list '.to existence rest) :axiom '(IOTA))
                        (list (+ n 1) rest :ir (list 'MP n existence-at))
                        (list (+ n 2) conclusion :ir (list 'MP (+ n 1) uniqueness-at)))))))))

(defun define-function-by-description (ledger name arg-vars y-var y2-var a-formula
                                        existence-name uniqueness-name)
  "Admit function symbol NAME defined by A-FORMULA, after checking
EXISTENCE-NAME and UNIQUENESS-NAME: the abbreviation NAME(x) := the y
such that A, and the theorem NAME-DEF. ARG-VARS are A-FORMULA's argument
variables, Y-VAR its output variable; Y2-VAR is a distinct variable used
only to state uniqueness."
  (check-definition-shape ledger name arg-vars y-var y2-var a-formula)
  (let* ((existence (list '.exists y-var a-formula))
         (uniqueness (forall-prefix
                      (list y-var y2-var)
                      (list '.to a-formula
                            (list '.to (subst y2-var y-var a-formula) (list '.eq y-var y2-var)))))
         (package (symbol-package name))
         (schema-xs (loop for i from 1 to (length arg-vars)
                          collect (intern (format nil "?X~D" i) package)))
         (schema-y (intern "?Y" package))
         (schema-a (sublis (acons y-var schema-y (mapcar #'cons arg-vars schema-xs)) a-formula)))
    (loop for (theorem formula what) in (list (list existence-name existence "existence")
                                              (list uniqueness-name uniqueness "uniqueness"))
          unless (check-k-proof (list (list 0 (forall-prefix arg-vars formula) :th (list theorem)))
                                ledger)
            do (error "DEFINE-FUNCTION-BY-DESCRIPTION: ~S does not establish the required ~
                       ~A schema~%  ~S" theorem what formula))
    (admit-theorem
     (bootstrap-kernel-from-spec
      (list (list :abbreviation (cons name schema-xs) (list '.iota schema-y schema-a)))
      :ledger ledger
      ;; Lets LEDGER-COMMANDS save this as a command that replays, and
      ;; re-checks, through this function.
      :origin-note (list :by-description
                         (list :define-function-by-description name arg-vars y-var y2-var
                               a-formula existence-name uniqueness-name)))
     (intern (format nil "~A-DEF" (symbol-name name)) package)
     (definition-proof arg-vars existence existence-name uniqueness uniqueness-name
       (substitute-named y-var (cons name arg-vars) a-formula))
     (silent-log)
     :by-description)))
