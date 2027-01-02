;;;; persistence.lisp -- saving and loading a ledger as a command stream

(in-package :ledger-kernel)

;;; A saved ledger is not a dump of ENTRY structs or indices. It is the
;;; flat list of COMMANDS -- calls to the growth API -- that built it,
;;; replayed onto a starting ledger to rebuild it. A command is one of:
;;;   (:declare-atomic-wff-symbol SYM)
;;;   (:declare-variable-symbol SYM)
;;;   (:declare-predicate-schema-symbol SYM ARITY)
;;;   (:th     NAME RAW-PROOF)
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

(defun written-proof (e)
  "The proof of theorem E as it was written, with its own variable names."
  (second (entry-origin e)))

(defun entry-command (e)
  "The command that rebuilds entry E, or NIL: a primitive entry comes back
from its .system file, and a definition's NAME-DEF from replaying the
definition, which is saved once, at its abbreviation."
  (let ((origin (entry-origin e)) (payload (entry-payload e)))
    (if (eq (first origin) :primitive)
        (and (eq (entry-kind e) 'abbreviation) (by-description-command e))
        (case (entry-kind e)
          (atomic-wff-symbol (list :declare-atomic-wff-symbol payload))
          (variable-symbol (list :declare-variable-symbol payload))
          (predicate-schema-symbol (list* :declare-predicate-schema-symbol payload))
          (th (unless (eq (third origin) :by-description)
                (list :th (entry-rule-name e) (written-proof e))))))))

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

(defun module-commands (module ledger)
  "The commands of a file that rebuilds the entries MODULE of LEDGER: the
record of what they rest on (foundations.lisp), then one for each."
  (cons (module-record module ledger) (remove nil (mapcar #'entry-command module))))

(defun write-commands (commands out)
  "Write COMMANDS to the stream OUT as S-expressions that
READ-FORMS-FROM-FILE reads back, each line of a proof on a line."
  (with-standard-io-syntax
    (let ((*package* (find-package :ledger-kernel)) (*print-case* :downcase)
          (*print-readably* nil))
      (dolist (command commands)
        (case (first command)
          ;; (:th NAME LINES) and (:rests-on HASH GROUPS)
          ((:th :rests-on) (destructuring-bind (op name lines) command
                             (format out "(~S ~S~% (~{~S~^~%  ~}))~%" op name lines)))
          (t (format out "~S~%" command)))))))

(defun write-commands-to-file (commands path)
  "WRITE-COMMANDS to the file PATH."
  (with-open-file (out path :direction :output :if-exists :supersede :if-does-not-exist :create)
    (write-commands commands out))
  path)

(defun write-ledger-to-file (ledger path)
  "Write LEDGER's own entries, those that are not from a .system file, to
PATH (MODULE-COMMANDS)."
  (write-commands-to-file
   (module-commands (remove-if (lambda (e) (and (eq (first (entry-origin e)) :primitive)
                                                (not (by-description-p e))))
                               (ledger-entries ledger))
                    ledger)
   path))

(defun read-ledger-from-file (path &key (log (silent-log))
                                     (ledger (error "READ-LEDGER-FROM-FILE: :LEDGER is required.")))
  "Replay the commands in PATH onto LEDGER, re-verifying each one."
  (ledger-from-commands (read-forms-from-file path) :log log :ledger ledger))
