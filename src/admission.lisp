;;;; admission.lisp -- admitting checked theorems (CHECK-AND-EXTEND)

(in-package :ledger-kernel)

(defun refuse-admission (log name fmt &rest args)
  "Signal that entry NAME is not admitted, for the reason FMT, ARGS."
  (log-result log nil "admission of ~S" name)
  (error "~S is not admitted: ~?" name fmt args))

(defun check-admissible-text (name written ledger log)
  "Refuse a NAME that is not one (NAME-P) or is taken -- TH and TH-DED entries are cited by bare
name, so a second one would be ambiguous or shadow the first -- and
WRITTEN input that is not written syntax."
  (unless (name-p name)
    (refuse-admission log name "its name must be a symbol."))
  (when (derived-entries name ledger)
    (refuse-admission log name "the name is already used by a TH/TH-DED entry."))
  (when (contains-kernel-form-p written)
    (refuse-admission log name "it contains a raw (:bv n), a binder without its ~
                                variable, or an @-form; write bound variables by name.")))

(defun check-and-extend (ledger kind name raw-proof &optional (log (silent-log)))
  "Check RAW-PROOF against LEDGER and return a new ledger with TH entry NAME
appended; its conclusion is the last line. Signals an error if KIND is not
TH, NAME is taken, or the proof is rejected."
  (unless (eq kind 'th)
    (refuse-admission log name "KIND must be TH, got ~S." kind))
  (admit-theorem ledger name raw-proof log))

(defun admit-theorem (ledger name raw-proof log &rest origin-note)
  "CHECK-AND-EXTEND's work. The payload, which citations read, is the kernel
form; the ORIGIN (:DERIVED RAW-PROOF . ORIGIN-NOTE) keeps the proof as
written, for display and saving."
  (check-admissible-text name raw-proof ledger log)
  (let ((proof (named->db raw-proof ledger)))
    (multiple-value-bind (ok bad) (with-verdict-cache () (%check-k-proof proof ledger log))
      (unless ok
        (refuse-admission log name "line ~S of its proof is rejected." bad)))
    (log-result log t "admission of ~S" name)
    (ledger-append ledger 'th (list name proof) (list* :derived raw-proof origin-note))))
