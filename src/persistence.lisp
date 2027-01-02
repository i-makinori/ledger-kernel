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

(defun read-ledger-from-file (path &key (log (silent-log))
                                     (ledger (error "READ-LEDGER-FROM-FILE: :LEDGER is required.")))
  "Replay the commands in PATH onto LEDGER, re-verifying each one."
  (ledger-from-commands (read-forms-from-file path) :log log :ledger ledger))
