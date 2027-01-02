;;;; run.lisp -- entry point that runs every self-test suite

(in-package :ledger-kernel)

(defun run-all-self-tests ()
  "Run every self-test suite. Prints one [pass]/[FAIL] line per check and a
summary. Returns T if every check passed (second value: (PASSED FAILED))."
  (call-with-tally
   "self-tests"
   (lambda ()
     (mapc #'funcall
           '(run-self-tests
             run-side-condition-self-tests
             run-vocabulary-self-tests
             run-type-condition-self-tests
             run-foundations-self-tests
             run-classical-logic-self-tests
             run-derived-entry-memoization-self-tests
             run-iota-self-tests
             run-exists-elim-self-tests
             run-function-definition-self-tests
             run-connectives-self-tests
             run-zf-self-tests
             run-empty-set-self-tests
             run-predicate-schema-self-tests
             run-peano-library-self-tests
             run-debruijn-self-tests
             test-library-is-made-from-its-sources)))))
