;;;; package.lisp -- ledger-kernel
;;;;
;;;; A Hilbert-style proof checker. Its state is one immutable LEDGER of
;;;; numbered entries; every function takes the ledger it reads and returns
;;;; the one it makes. No function changes a global: the only special
;;;; variable that holds state, *VERDICTS* (remember.lisp), is bound for
;;;; the extent of one check or load and changes only its speed.
;;;;
;;;; Layers, in loading order:
;;;;   data   tree, treap, ledger, vocabulary, debruijn, abbreviation
;;;;   kernel meta, pattern, remember, judgement, proof, schema, memoization,
;;;;          citation, k-proof, admission
;;;;   tools  sha256, foundations,
;;;;          reading, persistence, system-rules,
;;;;          system-spec, function-definition, library: build or load
;;;;          ledgers; every derived entry passes the kernel. (The axioms
;;;;          and rules of a .system file are trusted.)
;;;;
;;;; Programs that make proofs are in another repository, ledger-math-library,
;;;; and the web UI and other tools in ledger-tools.

(defpackage :ledger-kernel
  (:use :cl)
  (:export #:entry-k #:entry-kind #:entry-payload #:entry-origin
           #:ledger-append #:ledger-entries
           #:declare-atomic-wff-symbol #:declare-variable-symbol
           #:declare-predicate-schema-symbol
           #:judgement? #:check-k-proof
           #:check-and-extend
           #:define-function-by-description
           #:make-log-config #:silent-log
           #:*memoize-citations* #:with-verdict-cache
           #:ledger-commands #:ledger-from-commands
           #:write-ledger-to-file #:read-ledger-from-file #:write-commands-to-file
           #:bootstrap-kernel-from-spec #:bootstrap-kernel-from-spec-file
           #:read-system-spec-from-file
           #:load-file #:load-files #:load-theory #:foundations
           #:run-self-tests))

(in-package :ledger-kernel)
