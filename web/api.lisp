;;;; api.lisp -- JSON-ready views of worlds, entries and proofs
;;;;
;;;; Every function here takes the world it describes and returns plain data
;;;; (json.lisp). Nothing talks HTTP, so all of it can be used from the REPL.

(in-package :ledger-kernel)

(defun formula-json (formula world)
  "TEXT and SEXP of FORMULA, and SEGMENTS: the text in pieces, each symbol
linked to the entry that introduced it."
  (let ((segments (render-formula-segments formula (world-ledger world)
                                           (lambda (sym) (symbol-entry-number sym world)))))
    (json-obj "text" (format nil "~{~A~}" (mapcar #'car segments))
              "sexp" (render-sexp formula)
              "segments" (json-map (lambda (piece)
                                     (destructuring-bind (text . k) piece
                                       (if k (json-obj "t" text "k" k) (json-obj "t" text))))
                                   segments))))

(defun kind-string (kind) (string-downcase (symbol-name kind)))

;;; --- Worlds and entry lists --------------------------------------------------

(defun api-worlds (worlds)
  (json-map (lambda (w)
              (json-obj "id" (world-id w) "title" (world-title w)
                        "entries" (ledger-count (world-ledger w))
                        "modules" (json-map #'first (world-modules w))))
            worlds))

(defun entry-reference-json (world e)
  "What every mention of entry E says: its number, name, kind and module."
  (json-obj "k" (entry-k e)
            "name" (render-sexp (entry-name e))
            "kind" (kind-string (entry-kind e))
            "module" (entry-module world (entry-k e))))

(defun entry-texts (world e)
  "(VALUES premises conclusion) of E as plain text."
  (let ((ledger (world-ledger world)))
    (multiple-value-bind (premises conclusion) (entry-statement e ledger)
      (values (mapcar (lambda (f) (render-formula f ledger)) premises)
              (render-formula conclusion ledger)))))

(defun entry-summary-json (world e)
  (multiple-value-bind (premises conclusion) (entry-texts world e)
    (json-merge (entry-reference-json world e)
                (json-obj "origin" (kind-string (car (entry-origin e)))
                          "aux" (json-bool (entry-aux-p e))
                          "hasProof" (json-bool (derived-kind-p (entry-kind e)))
                          "premises" (json-arr premises)
                          "text" conclusion))))

(defun entry-link-json (world k)
  "A short reference to entry number K, for lists of links."
  (let ((e (ledger-entry (world-ledger world) k)))
    (multiple-value-bind (premises conclusion) (entry-texts world e)
      (json-merge (entry-reference-json world e)
                  (json-obj "text" (format nil "~@[~{~A~^, ~} ⊢ ~]~A" premises conclusion))))))

(defun entry-links-json (world numbers)
  (json-map (lambda (k) (entry-link-json world k)) numbers))

(defun api-entries (world)
  (json-map (lambda (e) (entry-summary-json world e)) (ledger-entries (world-ledger world))))

;;; --- One entry, with its proof -------------------------------------------------

(defun proof-line-json (line proof world &rest more)
  "One LINE of PROOF; MORE is further keys and values."
  (destructuring-bind (number formula role by) line
    (let* ((args (and (consp by) (cdr by)))
           (line-args (if (member role '(:th :th-ded)) (values (split-citation-inst args)) args))
           (cited (find-cited-entry line (world-ledger world))))
      (apply #'json-obj
             "n" (render-sexp number)
             "formula" (formula-json formula world)
             "role" (kind-string role)
             "rule" (and (consp by) (render-sexp (car by)))
             "args" (json-map #'render-sexp args)
             "refs" (json-map #'render-sexp
                              (remove-if-not (lambda (a) (assoc a proof :test #'equal)) line-args))
             "cite" (and cited (json-obj "k" (entry-k cited)
                                         "kind" (kind-string (entry-kind cited))))
             more))))

(defun foundations-json (world k)
  "What entry K ultimately rests on: axioms, definitions, inference rules,
and whether the Deduction Theorem was trusted on the way. NIL for entries
that are not axioms, rules or derived entries."
  (let ((ledger (world-ledger world)))
    (when (member (entry-kind (ledger-entry ledger k)) '(axiom irule th th-ded))
      (multiple-value-bind (ks trusted) (entry-foundations (world-deps world) k)
        (flet ((links (group)
                 (entry-links-json
                  world
                  (remove group (sort (copy-list ks) #'<)
                          :test-not #'eq
                          :key (lambda (k)
                                 (let ((e (ledger-entry ledger k)))
                                   (cond ((eq (entry-kind e) 'irule) :rule)
                                         ((definition-entry-p e) :definition)
                                         (t :axiom))))))))
          (json-obj "axioms" (links :axiom)
                    "definitions" (links :definition)
                    "rules" (links :rule)
                    "deductionMeta" (json-bool trusted)))))))

(defun api-entry (world k)
  (let* ((ledger (world-ledger world))
         (deps (world-deps world))
         (e (or (ledger-entry ledger k)
                (error "No entry ~D in world ~S." k (world-id world))))
         (proof (entry-proof e ledger))
         (ded-p (eq (entry-kind e) 'th-ded)))
    (multiple-value-bind (premises conclusion) (entry-statement e ledger)
      (json-merge
       (entry-summary-json world e)
       (json-obj
        "conclusion" (formula-json conclusion world)
        "premiseFormulas" (json-map (lambda (f) (formula-json f world)) premises)
        "conditions" (json-map #'render-sexp (entry-conditions e))
        "discharged" (and ded-p (formula-json (entry-discharged e ledger) world))
        "expanded" (json-bool (and ded-p (deduction-entry-expanded-p e)))
        "proof" (and proof (json-map (lambda (line) (proof-line-json line proof world)) proof))
        "usedBy" (entry-links-json world (entry-used-by deps k))
        "dependents" (entry-dependents-count deps k)
        "foundations" (foundations-json world k)
        ;; Editable text, one line per proof line.
        "proofSexp" (and proof (format nil "(~{~A~^~% ~})" (mapcar #'render-sexp proof))))))))
