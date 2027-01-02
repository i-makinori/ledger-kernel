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

(defsystem "ledger-kernel/prover"
  :description "Makes proofs for the kernel to check (outside the trusted kernel)."
  :license "MIT"
  :depends-on ("ledger-kernel")
  :pathname "prover/"
  :serial t
  :components ((:file "written-form")
               (:file "deduction-rules")
               (:file "deduction")
               (:file "source")))

(defsystem "ledger-kernel/tests"
  :description "Self tests for ledger-kernel."
  :license "MIT"
  :depends-on ("ledger-kernel/prover")
  :pathname "tests/"
  :serial t
  :components ((:file "framework")
               (:file "core-tests")
               (:file "deduction-tests")
               (:file "side-condition-tests")
               (:file "vocabulary-tests")
               (:file "type-condition-tests")
               (:file "foundations-tests")
               (:file "persistence-tests")
               (:file "arithmetic-tests")
               (:file "classical-logic-tests")
               (:file "memoization-tests")
               (:file "iota-tests")
               (:file "exists-elim-tests")
               (:file "function-definition-tests")
               (:file "connectives-tests")
               (:file "zf-tests")
               (:file "empty-set-tests")
               (:file "predicate-schema-tests")
               (:file "peano-library-tests")
               (:file "debruijn-tests")
               (:file "run"))
  :perform (test-op (o c)
             (unless (uiop:symbol-call :ledger-kernel :run-all-self-tests)
               (error "ledger-kernel self-tests failed."))))

(defsystem "ledger-kernel/web"
  :description "Web UI for browsing ledgers and checking proofs (outside the trusted kernel)."
  :license "MIT"
  :depends-on ("ledger-kernel" "hunchentoot" "yason")
  :pathname "web/"
  :serial t
  :components ((:file "package")
               (:file "json")
               (:file "render")
               (:file "display")
               (:file "deps")
               (:file "worlds")
               (:file "api")
               (:file "safe-read")
               (:file "check")
               (:file "server")
               (:file "static-export"))
  :in-order-to ((test-op (test-op "ledger-kernel/web/tests"))))

(defsystem "ledger-kernel/web/tests"
  :description "Tests for the web UI's renderer and JSON API."
  :depends-on ("ledger-kernel/web" "ledger-kernel/tests")
  :pathname "web/"
  :components ((:file "tests"))
  :perform (test-op (o c)
             (unless (uiop:symbol-call :ledger-kernel :run-web-self-tests)
               (error "ledger-kernel web self-tests failed."))))
