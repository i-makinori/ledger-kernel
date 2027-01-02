;;;; persistence.lisp -- saving and loading a ledger as a command stream

(in-package :ledger-kernel)

;;; A saved ledger is not a dump of ENTRY structs or indices. It is the
;;; flat list of COMMANDS -- calls to the growth API -- that built it,
;;; replayed onto a starting ledger to rebuild it. A command is one of:
;;;   (:declare-atomic-wff-symbol SYM)
;;;   (:declare-variable-symbol SYM)
;;;   (:declare-predicate-schema-symbol SYM ARITY)
;;;   (:th     NAME RAW-PROOF)
;;;   (:th-ded NAME HYP-FORMULA RAW-PROOF)
;;;   (:define-function-by-description NAME ARG-VARS Y-VAR Y2-VAR A-FORMULA
;;;                                    EXISTENCE-NAME UNIQUENESS-NAME)
;;;
;;; The first command may be a record of what the others rest on,
;;;   (:rests-on HASH ((KIND NAME...) ...))        -- see foundations.lisp
;;;
;;; :PRIMITIVE entries are not written: they come from .system files, so
;;; a stream must be replayed onto a ledger bootstrapped from the same
;;; .system files. The exception is a DEFINE-FUNCTION-BY-DESCRIPTION
;;; definition, written as its command (at its abbreviation entry) so that
;;; it is replayed and re-checked; its NAME-DEF theorem is not written,
;;; since replaying the command proves it again.
;;;
;;; Loading is not privileged: every command is re-verified through the
;;; ordinary gates, so a corrupted or hand-edited file can fail to load
;;; but cannot smuggle in an unverified entry.

(defun entry-source-payload (e)
  "E's payload as it was written: (NAME PROOF) of a TH and (NAME HYP PROOF)
of a TH-DED, with their own variable names, from the ORIGIN. Other entries'
payloads are returned unchanged."
  (let ((name (entry-rule-name e)) (written (rest (entry-origin e))))
    (case (entry-kind e)
      (th (list name (first written)))
      (th-ded (list name (first written) (second written)))
      (t (entry-payload e)))))

(defun entry-command (e)
  "The command that rebuilds entry E, or NIL: a primitive entry comes back
from its .system file, a definition's NAME-DEF from replaying the
definition, which is saved once, at its abbreviation, and the implication of
an inference law from replaying the theorem that needed it."
  (let ((origin (entry-origin e)) (payload (entry-payload e)))
    (if (eq (first origin) :primitive)
        (and (eq (entry-kind e) 'abbreviation) (by-description-command e))
        (case (entry-kind e)
          (atomic-wff-symbol (list :declare-atomic-wff-symbol payload))
          (variable-symbol (list :declare-variable-symbol payload))
          (predicate-schema-symbol (list* :declare-predicate-schema-symbol payload))
          (th (unless (member (third origin) '(:by-description :implication-of))
                (cons :th (entry-source-payload e))))
          (th-ded (cons :th-ded (entry-source-payload e)))))))

(defun by-description-command (e)
  "The (:DEFINE-FUNCTION-BY-DESCRIPTION ...) command recorded in the
abbreviation entry of a definition, or NIL."
  (let ((origin (entry-origin e)))
    (and (eq (first origin) :primitive) (eq (second origin) :by-description) (third origin))))

(defun ledger-commands (ledger)
  "The command stream that rebuilds LEDGER's non-primitive entries, in
admission order."
  (remove nil (mapcar #'entry-command (ledger-entries ledger))))

(defun replay-command (ledger command &optional (log (silent-log)))
  "LEDGER extended by COMMAND, through the ordinary growth API."
  (destructuring-bind (op . args) command
    (case op
      (:declare-atomic-wff-symbol (apply #'declare-atomic-wff-symbol ledger args))
      (:declare-variable-symbol (apply #'declare-variable-symbol ledger args))
      (:declare-predicate-schema-symbol (apply #'declare-predicate-schema-symbol ledger args))
      (:th (destructuring-bind (name raw-proof) args
             (check-and-extend ledger 'th name raw-proof log)))
      (:th-ded (destructuring-bind (name hyp-formula raw-proof) args
                 (check-and-extend-by-deduction-direct ledger name hyp-formula raw-proof log)))
      (:define-function-by-description (apply #'define-function-by-description ledger args))
      (t (error "LEDGER-FROM-COMMANDS: unknown command ~S" command)))))

(defun ledger-from-commands (commands &key (log (silent-log))
                                        (ledger (error "LEDGER-FROM-COMMANDS: :LEDGER is required.")))
  "Replay COMMANDS in order onto LEDGER, which must carry the primitive base
they were written against; it may also be an already-grown ledger, so
separate files can be chained as modules. If the first command is a record,
(:rests-on ...), it is checked against LEDGER before the others are replayed
and against what they turn out to rest on afterwards (foundations.lisp)."
  (let* ((record (and (consp (first commands)) (eq (car (first commands)) :rests-on)
                      (first commands)))
         (base (ledger-count ledger)))
    (when record (check-record record ledger))
    (let ((result (with-verdict-cache ()
                    (reduce (lambda (ledger command) (replay-command ledger command log))
                            (if record (rest commands) commands)
                            :initial-value ledger))))
      (when record
        (check-record-complete record (nthcdr base (ledger-entries result)) result))
      result)))

(defun write-commands-to-file (commands path)
  "Write COMMANDS to PATH as plain S-expressions, one per line. *PACKAGE*
is bound to LEDGER-KERNEL so symbols read back as the same symbols."
  (with-open-file (out path :direction :output :if-exists :supersede :if-does-not-exist :create)
    (let ((*package* (find-package :ledger-kernel))
          (*print-case* :downcase))
      (dolist (cmd commands)
        (prin1 cmd out)
        (terpri out))))
  path)

(defun write-ledger-to-file (ledger path)
  "Write LEDGER's command stream (LEDGER-COMMANDS) to PATH, preceded by the
record of what it rests on."
  (let ((own (remove-if (lambda (e) (and (eq (first (entry-origin e)) :primitive)
                                         (not (by-description-p e))))
                        (ledger-entries ledger))))
    (write-commands-to-file (cons (module-record own ledger) (ledger-commands ledger)) path)))

(defparameter *max-form-depth* 2000
  "Deepest car/cdr nesting accepted in a formula read from a file. The
kernel walks formulas recursively, so deeper data could exhaust the stack.
The libraries stay below 100. The number of lines of a proof has no limit.")

(defun command-proof (form)
  "The list of proof lines in the command FORM, or NIL."
  (and (consp form) (member (car form) '(:th :th-ded)) (proper-list-p form)
       (car (last form))))

(defun check-plain-tree (form path)
  "Signal an error unless FORM is a finite tree: no cons reachable twice
(the reader shares conses only for #n= / #n#, which also make cycles)
and no nesting deeper than *MAX-FORM-DEPTH*, not counting the way along the
lines of a proof. Iterative, so a hostile form cannot exhaust the stack
here; linear in FORM's size."
  (let ((seen (make-hash-table :test #'eq))
        (proof (command-proof form))
        (stack (list (list form 0 nil))))
    (loop while stack
          do (destructuring-bind (x depth lines-p) (pop stack)
               (when (consp x)
                 (when (gethash x seen)
                   (error "READ-FORMS-FROM-FILE: ~A contains shared or circular ~
                           structure (#n= / #n#), which is not allowed." path))
                 (when (> depth *max-form-depth*)
                   (error "READ-FORMS-FROM-FILE: ~A nests deeper than ~D." path *max-form-depth*))
                 (setf (gethash x seen) t)
                 (let ((lines-p (or lines-p (eq x proof))))
                   (push (list (car x) (1+ depth) nil) stack)
                   (push (list (cdr x) (if lines-p depth (1+ depth)) lines-p) stack)))))
    form))

(defun check-plain-text (path)
  "Signal an error unless the text of PATH can be read without surprises:
parentheses at most *MAX-FORM-DEPTH* deep, and none of the reader's own
notations (quotes, backquotes, commas, #...) but #| comments |#. The
reader recurses on all of these, and its stack overflow cannot always be
caught, so this looks at the characters before anything is read."
  (with-open-file (in path :direction :input)
    (let ((depth 0) (start-p t))        ; START-P: a token may start here
      (labels ((next () (read-char in nil))
               (fail (fmt &rest args) (error "READ-FORMS-FROM-FILE: ~A ~?" path fmt args))
               (skip-to (end)
                 (loop for c = (next) until (or (null c) (char= c end))
                       when (char= c #\\) do (next)))
               (skip-block-comment ()
                 (loop with level = 1
                       while (plusp level)
                       do (let ((c (next)) (after (peek-char nil in nil)))
                            (cond ((null c) (return))
                                  ((and (eql c #\|) (eql after #\#)) (next) (decf level))
                                  ((and (eql c #\#) (eql after #\|)) (next) (incf level)))))))
        (loop for c = (next) while c
              do (case c
                   (#\( (when (> (incf depth) *max-form-depth*)
                          (fail "nests deeper than ~D." *max-form-depth*)))
                   (#\) (decf depth))
                   (#\; (loop for c = (next) until (or (null c) (char= c #\Newline))))
                   ((#\" #\|) (skip-to c))
                   (#\\ (next))
                   ((#\' #\` #\,) (fail "uses the character ~A, which is not allowed in names or lists." c))
                   (#\# (when start-p
                          (if (eql (peek-char nil in nil) #\|)
                              (progn (next) (skip-block-comment) (setf c #\Space))
                              (fail "uses # notation, which is not allowed.")))))
                 (setf start-p (find c '(#\( #\) #\" #\; #\Space #\Tab #\Newline #\Return #\Page))))))))

(defun read-forms-from-file (path)
  "Every top-level form in PATH, read as data only: standard readtable,
*READ-EVAL* NIL (so #. cannot run code), symbols in LEDGER-KERNEL, and
each form a plain finite tree (CHECK-PLAIN-TEXT, CHECK-PLAIN-TREE). A
hostile .ledger or .system file can fail to load but cannot execute or
hang the checker."
  (check-plain-text path)
  (with-open-file (in path :direction :input)
    (with-standard-io-syntax
      (let ((*read-eval* nil)
            (*package* (find-package :ledger-kernel)))
        (handler-case
            (loop for form = (read in nil in)   ; the stream itself as EOF marker
                  until (eq form in)
                  collect (check-plain-tree form path))
          ;; The reader itself recurses on nesting; turn a stack overflow
          ;; into an ordinary error instead of killing the process.
          (storage-condition ()
            (error "READ-FORMS-FROM-FILE: ~A nests too deeply to read." path)))))))

(defun read-ledger-from-file (path &key (log (silent-log))
                                     (ledger (error "READ-LEDGER-FROM-FILE: :LEDGER is required.")))
  "Replay the commands in PATH onto LEDGER, re-verifying each one."
  (ledger-from-commands (read-forms-from-file path) :log log :ledger ledger))
