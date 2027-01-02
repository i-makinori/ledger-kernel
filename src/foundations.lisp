;;;; foundations.lisp -- what a theorem rests on, and the record of it that
;;;; a .ledger file carries

(in-package :ledger-kernel)

;;; "Proved" always means proved from certain axioms. FOUNDATIONS says from
;;; which ones. It reads the proofs the kernel checked, so a TH-DED counts
;;; what its expansion uses.

(defun find-cited-entry (line ledger)
  "The entry that the justification of proof LINE refers to, or NIL."
  (destructuring-bind (role by) (cddr line)
    (and (consp by)
         (first (entries-named (car by)
                               (case role
                                 (:axiom '(axiom))
                                 (:ir '(irule))
                                 ((:th :th-ded) '(th th-ded)))
                               ledger)))))

(defun cited-numbers (proof ledger)
  "The numbers of the entries that the lines of PROOF cite, each once."
  (remove-duplicates (loop for line in proof
                           for cited = (find-cited-entry line ledger)
                           when cited collect (entry-k cited))
                     :from-end t))

(defun definition-entry-p (e)
  "T for the theorem NAME-DEF that DEFINE-FUNCTION-BY-DESCRIPTION proves."
  (let ((origin (entry-origin e)))
    (and (eq (first origin) :derived) (eq (third origin) :by-description))))

(defun foundations-table (ledger)
  "A hash table from the number of each entry of LEDGER to those of the
axioms, inference rules and definitions it rests on. An entry only cites
earlier ones, so one pass in admission order is enough."
  (let ((table (make-hash-table)))
    (dolist (e (ledger-entries ledger) table)
      (let ((k (entry-k e)))
        (setf (gethash k table)
              (cond ((member (entry-kind e) '(axiom irule)) (list k))
                    ((derived-kind-p (entry-kind e))
                     (union (and (definition-entry-p e) (list k))
                            (proof-foundations (second (entry-payload e)) ledger table)))))))))

(defun proof-foundations (proof ledger table)
  "The numbers of what PROOF rests on, given the FOUNDATIONS-TABLE of LEDGER."
  (reduce #'union (mapcar (lambda (k) (gethash k table)) (cited-numbers proof ledger))
          :initial-value nil))

(defun foundations (name ledger)
  "The names of the axioms and inference rules that theorem NAME rests on."
  (let ((e (or (first (derived-entries name ledger)) (error "No theorem ~S." name))))
    (loop for k in (sort (copy-list (gethash (entry-k e) (foundations-table ledger))) #'<)
          for entry = (ledger-entry ledger k)
          when (member (entry-kind entry) '(axiom irule)) collect (entry-rule-name entry))))

;;; --- Records: (:rests-on HASH ((KIND NAME...) ...)) -------------------------
;;;
;;; The first command of a .ledger file may say which part of the system its
;;; theorems rest on: the axioms and inference rules, and, since they fix
;;; what the formulas mean, the formation rules, the abbreviations and the
;;; form of a discharge. HASH is the SHA-256 of their contents. Entries that
;;; the file does not use are not listed, so one file can serve several
;;; theories. Loading compares the record with what the file turns out to
;;; rest on, here and now: a changed axiom, or a false record, is an error.
;;;
;;; A file without a record is accepted: a hand-written one need not have it.

(defun basis-entry-name (e)
  "The name of E in a record; NIL for the discharge form, which has none."
  (case (entry-kind e)
    (abbreviation (car (first (entry-payload e))))
    (deduction-discharge nil)
    (t (first (entry-payload e)))))

(defun by-description-p (e)
  (and (eq (entry-kind e) 'abbreviation) (by-description-command e) t))

(defun module-basis (module ledger)
  "The entries of LEDGER that the entries MODULE rest on, as above. Those of
MODULE itself (its own definitions) are not part of it."
  (let* ((table (foundations-table ledger))
         (rules (mapcar (lambda (k) (ledger-entry ledger k))
                        (reduce #'union (mapcar (lambda (e) (gethash (entry-k e) table)) module)
                                :initial-value nil)))
         (rules (remove-if-not (lambda (e) (member (entry-kind e) '(axiom irule))) rules))
         (outside (set-difference (ledger-entries ledger) module))
         (symbols (make-hash-table :test #'eq)))
    (labels ((note (tree) (fold-leaves (lambda (acc x) (setf (gethash x symbols) t) acc) nil tree))
             (of-kinds (&rest kinds)
               (remove-if-not (lambda (e) (member (entry-kind e) kinds)) outside))
             (used-p (e head) (or (null head) (and (gethash head symbols) (progn (note (entry-payload e)) t)))))
      (dolist (e module) (note (entry-origin e)) (note (entry-payload e)))
      (dolist (e rules) (note (entry-payload e)))
      (let ((discharge (and (find 'th-ded module :key #'entry-kind) (of-kinds 'deduction-discharge))))
        (append rules discharge
                ;; Before the formation rules: their bodies use those.
                (remove-if-not (lambda (e) (used-p e (basis-entry-name e))) (of-kinds 'abbreviation))
                (remove-if-not (lambda (e) (used-p e (formation-head (second (third (entry-payload e))))))
                               (of-kinds 'term? 'wff? 'var?)))))))

(defun make-record (entries)
  "The record of a basis ENTRIES."
  (let* ((kinds '(axiom irule deduction-discharge abbreviation term? wff? var?))
         (groups (loop for kind in kinds
                       for group = (remove kind entries :key #'entry-kind :test-not #'eq)
                       when group
                         collect (sort group #'string< :key (lambda (e) (string (basis-entry-name e))))))
         (text (with-standard-io-syntax
                 (let ((*package* (find-package :ledger-kernel)))
                   (prin1-to-string (loop for group in groups
                                          append (loop for e in group
                                                       collect (list (entry-kind e) (entry-payload e)))))))))
    (list :rests-on (sha256 text)
          (loop for group in groups
                collect (cons (entry-kind (first group))
                              (remove nil (remove-duplicates (mapcar #'basis-entry-name group))))))))

(defun module-record (module ledger)
  "The record of the entries MODULE of LEDGER."
  (make-record (module-basis module ledger)))

(defun recorded-entries (record ledger)
  "The entries of LEDGER that RECORD names."
  (loop for (kind . names) in (third record)
        append (let ((entries (entries-of-kind kind ledger)))
                 (if (null names)
                     entries
                     (loop for name in names
                           append (or (remove name entries :key #'basis-entry-name :test-not #'eq)
                                      (error "The file rests on the ~(~A ~A~), which this system ~
                                              does not have." kind name)))))))

(defun check-record (record ledger)
  "Signal an error unless RECORD is well-formed and what it names has, in
LEDGER, the contents it had when the file was written."
  (unless (and (proper-list-p record) (= (length record) 3) (stringp (second record))
               (proper-list-p (third record)) (every #'consp (third record))
               (every #'proper-list-p (third record)))
    (error "A record must be (:rests-on HASH ((KIND NAME...) ...))."))
  (unless (equal (second record) (second (make-record (recorded-entries record ledger))))
    (error "The file was checked on a different system: something it rests on (~{~(~A~)~^, ~}) ~
            has other contents here." (mapcan (lambda (group) (copy-list (rest group))) (third record)))))

(defun check-record-complete (record module ledger)
  "Signal an error unless RECORD is exactly what MODULE rests on in LEDGER."
  (let ((actual (module-record module ledger)))
    (unless (equal record actual)
      (error "The file's record of what it rests on is wrong. It should be~%~S" actual))))
