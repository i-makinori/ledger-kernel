;;;; proof.lisp -- what a proof is: numbered lines

(in-package :ledger-kernel)

;;; A proof is a list of lines (NUMBER FORMULA ROLE BY). ROLE and BY:
;;;   :HYP             BY ignored                 -- an open hypothesis
;;;   :AXIOM           (axiom-name extra...)      -- an axiom instance
;;;   :IR              (irule-name n... extra...) -- a rule applied to lines n...
;;;   :TH or :TH-DED   (name n... [:inst binds])  -- cite a derived entry
;;; Any role other than :HYP/:AXIOM/:IR is treated as a derived citation,
;;; and either role finds a TH or TH-DED entry of that name.

(declaim (inline line-number line-formula line-role line-by))
(defun line-number (line) (first line))
(defun line-formula (line) (second line))
(defun line-role (line) (third line))
(defun line-by (line) (fourth line))

(defun name-p (x)
  "T iff X can name a theorem or a proof line: a symbol that is no marker."
  (and x (symbolp x) (not (keywordp x))))

(defun proof-line-p (x)
  "T iff X has the shape of a proof line, numbered by a non-negative integer
or a name."
  (and (proper-list-p x) (= (length x) 4)
       (or (typep (line-number x) '(integer 0)) (name-p (line-number x)))
       (or (eq (line-role x) :hyp)
           (and (consp (line-by x)) (proper-list-p (line-by x))))))

(defun proof-hypotheses (proof)
  (loop for line in proof when (eq (line-role line) :hyp) collect (line-formula line)))

(defun proof-conclusion (proof)
  (line-formula (car (last proof))))

(defun cited-formulas (numbers proven)
  "The formulas that the alist PROVEN has at line NUMBERS, or :MISSING."
  (let ((formulas (mapcar (lambda (n) (cdr (assoc n proven :test #'equal))) numbers)))
    (if (member nil formulas) :missing formulas)))

;;; --- The arguments of a justification ------------------------------------------

(defun split-citation-inst (args)
  "Split a derived citation's ARGS into (VALUES LINE-NUMBERS INST-LIST OK).
OK is NIL when :INST is present but not followed by exactly one list."
  (let ((tail (member :inst args)))
    (values (ldiff args tail)
            (second tail)
            (or (null tail)
                (and (= (length tail) 2) (listp (second tail)))))))

(defun line-references (line ledger)
  "(VALUES NUMBERS REST): the numbers of the lines LINE cites, and the
remaining arguments of its justification."
  (let ((args (cdr (line-by line))))
    (case (line-role line)
      ((:hyp :axiom) (values nil args))
      (:ir (let* ((rule (first (entries-named (car (line-by line)) '(irule) ledger)))
                  (count (min (length args) (if rule (length (rule-patterns rule)) 0))))
             (values (subseq args 0 count) (nthcdr count args))))
      (t (let ((tail (member :inst args)))
           (values (ldiff args tail) tail))))))

(defun instantiate-proof (proof binds)
  "Apply BINDS to every formula and justification argument of PROOF, leaving
rule names and PROOF's own line numbers alone. In an :INST list each item's
head -- (A formula), (P (x) body), (v term) -- names a symbol of the CITED
entry, so only the rest of the item is instantiated."
  (labels ((number-p (x)
             (or (integerp x) (and (assoc x proof :test #'equal) t)))
           (inst (x) (instantiate-schema-atoms x binds))
           (inst-item (item)
             (if (consp item) (recons item (car item) (inst (cdr item))) item))
           (inst-args (args)
             (cond ((null args) nil)
                   ((and (eq (car args) :inst) (consp (cdr args)) (listp (second args)))
                    (list* :inst (mapcar #'inst-item (second args)) (inst-args (cddr args))))
                   (t (recons args
                              (if (number-p (car args)) (car args) (inst (car args)))
                              (inst-args (cdr args)))))))
    (if (null binds)
        proof
        (mapcar (lambda (line)
                  (destructuring-bind (number formula role by) line
                    (list number (inst formula) role
                          (if (consp by) (recons by (car by) (inst-args (cdr by))) by))))
                proof))))

;;; --- Optional logging ------------------------------------------------------------
;;;
;;; A LOG-CONFIG only gates printing; it never affects a verdict.
;;;   ERRORS       -- print each rejected line or entry.
;;;   APPLICATIONS -- print each accepted one likewise, giving a trace.

(defstruct (log-config (:constructor make-log-config (&key errors applications)))
  (errors nil :read-only t)
  (applications nil :read-only t))

(defun silent-log ()
  "The default LOG-CONFIG: nothing is printed."
  (make-log-config))

(defun log-result (log ok fmt &rest args)
  "Print an outcome OK, described by FMT and ARGS, if LOG asks for it."
  (when (if ok (log-config-applications log) (log-config-errors log))
    (format t "~&[~:[REJECT~;accept~]] ~?~%" ok fmt args)))
