;;;; check.lisp -- checking a proof typed in the editor

(in-package :ledger-kernel)

(defconstant +check-timeout-seconds+ 20
  "Re-verification can be expensive; by default a check taking longer is
abandoned.")

(defconstant +max-proof-text-length+ 200000)

(defun read-proof-text (text)
  "Parse TEXT into a raw proof with SAFE-READ-FORMS: nothing is evaluated
and no symbol is created. Accepts either one list of lines, ((0 ...) (1
...)), or the lines themselves. Returns (VALUES RAW-PROOF ERROR-STRING)."
  (handler-case
      (let* ((forms (if (> (length text) +max-proof-text-length+)
                        (safe-read-fail "the text is too long.")
                        (safe-read-forms text)))
             (proof (if (and (null (rest forms)) (consp (first forms)) (consp (first (first forms))))
                        (first forms)
                        forms))
             (bad (position-if-not #'editor-line-p proof)))
        (cond (bad (values nil (format nil "Line ~D is not of the form (NUMBER FORMULA :ROLE (RULE ARG...)): ~A"
                                       (1+ bad) (render-sexp (nth bad proof)))))
              ((null proof) (values nil "The proof is empty."))
              (t proof)))
    (error (c) (values nil (format nil "Could not read the proof: ~A" c)))))

(defun editor-line-p (x)
  (and (proper-list-p x) (= (length x) 4) (keywordp (third x)) (listp (fourth x))))

(defun check-with-timeout (proof ledger timeout)
  "(VALUES OK FAILED-AT ERROR-STRING)."
  (flet ((failed (fmt &rest args) (values nil nil (apply #'format nil fmt args))))
    (handler-case
        #+sbcl (sb-ext:with-timeout timeout (check-k-proof proof ledger))
        #-sbcl (check-k-proof proof ledger)
      #+sbcl (sb-ext:timeout ()
               (failed "Checking took longer than ~D seconds and was stopped." timeout))
      (error (c) (failed "The checker signalled an error: ~A" c))
      ;; e.g. SB-KERNEL::CONTROL-STACK-EXHAUSTED, a STORAGE-CONDITION, not an ERROR
      (serious-condition (c) (failed "The checker ran out of resources: ~A" (type-of c))))))

(defun line-statuses (proof ok failed-at check-error)
  "For each line: \"accepted\", \"rejected\" (the first failing one) or
\"unchecked\" (not reached)."
  (let ((failed (cond (ok (length proof))
                      (check-error 0)
                      (t (or (position failed-at proof :key #'first :test #'equal) (length proof))))))
    (loop for nil in proof for i from 0
          collect (cond ((< i failed) "accepted")
                        ((and (= i failed) (not check-error)) "rejected")
                        (t "unchecked")))))

(defun api-check (world text &key (timeout +check-timeout-seconds+))
  "Check the proof in TEXT against WORLD's ledger and report on each line.
Nothing is added to the ledger."
  (multiple-value-bind (proof read-error) (read-proof-text text)
    (if read-error
        (json-obj "ok" (json-bool nil) "error" read-error "lines" (json-arr nil))
        (multiple-value-bind (ok failed-at check-error)
            (check-with-timeout proof (world-ledger world) timeout)
          (json-obj
           "ok" (json-bool ok)
           "error" check-error
           "failedAt" (and failed-at (render-sexp failed-at))
           "theory" (world-title world)
           ;; Accepted means accepted from these.
           "foundations" (and ok (foundations-json
                                  world
                                  (proof-foundations proof (world-ledger world)
                                                     (deps-foundations (world-deps world)))))
           "conclusion" (formula-json (proof-conclusion proof) world)
           "hypotheses" (json-map (lambda (f) (formula-json f world)) (proof-hypotheses proof))
           "lines" (map 'vector
                        (lambda (line status) (proof-line-json line proof world "status" status))
                        proof (line-statuses proof ok failed-at check-error)))))))
