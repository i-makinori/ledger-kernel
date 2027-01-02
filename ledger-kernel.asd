;;;; ledger-kernel.asd

(defsystem "ledger-kernel"
  :description "A minimal Hilbert-style proof checker built on an append-only ledger."
  :license "MIT"
  :author "i-makinori"
  :version "0.0.1" ;; prepre-alpha
  :pathname "src/"
  :serial t
  :components ((:file "package")
               (:file "tree")
               (:file "treap")
               (:file "ledger")
               (:file "vocabulary")
               (:file "debruijn")
               (:file "abbreviation")
               (:file "meta")
               (:file "pattern")
               (:file "remember")
               (:file "judgement")
               (:file "proof")
               (:file "schema")
               (:file "memoization")
               (:file "citation")
               (:file "k-proof")
               (:file "admission")
               (:file "sha256")
               (:file "foundations")
               (:file "reading")
               (:file "persistence")
               (:file "system-rules")
               (:file "system-spec")
               (:file "function-definition")
               (:file "library"))
  :in-order-to ((test-op (test-op "ledger-kernel/tests"))))

(defsystem "ledger-kernel/test-framework"
  :description "What tests of ledger-kernel, and of what is built on it, are written with."
  :license "MIT"
  :depends-on ("ledger-kernel")
  :pathname "tests/"
  :components ((:file "framework")))

(defsystem "ledger-kernel/tests"
  :description "Self tests for ledger-kernel."
  :license "MIT"
  :depends-on ("ledger-kernel/test-framework")
  :pathname "tests/"
  :serial t
  :components ((:file "fixtures")
               (:file "core-tests")
               (:file "side-condition-tests")
               (:file "vocabulary-tests")
               (:file "type-condition-tests")
               (:file "foundations-tests")
               (:file "persistence-tests")
               (:file "arithmetic-tests")
               (:file "memoization-tests")
               (:file "iota-tests")
               (:file "exists-elim-tests")
               (:file "function-definition-tests")
               (:file "connectives-tests")
               (:file "predicate-schema-tests")
               (:file "debruijn-tests")
               (:file "run"))
  :perform (test-op (o c)
             (unless (uiop:symbol-call :ledger-kernel :run-all-self-tests)
               (error "ledger-kernel self-tests failed."))))
