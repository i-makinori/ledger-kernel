;;;; memoization-tests.lisp -- Section 17: differential check for DERIVED-entry memoization
;;;; Part of the ledger-kernel system (see ledger-kernel.asd).

(in-package :ledger-kernel)

;;; Citing a theorem re-verifies its proof, so nested citations can cost
;;; exponential time without a cache. These tests check that the cache
;;; changes how fast a verdict is reached and never the verdict.

(defun build-doubling-chain (n &optional (prefix "THDBL"))
  "N TH entries T_0..T_(n-1), all proving (.to A (.to B A)) via axiom
II.1; T_0 cites the axiom directly, and every T_i (i>0) cites T_(i-1)
TWICE (two separate, redundant lines) -- the worst case for a checker
with no memoization."
  (let ((ledger (fol-kernel))
        (concl '(.to A (.to B A))))
    (setf ledger (check-and-extend ledger 'th (intern (format nil "~A0" prefix))
                                    (list (list 0 concl :axiom (list 'II.1)))))
    (loop for i from 1 below n
          for prev = (intern (format nil "~A~D" prefix (1- i)))
          do (setf ledger
                   (check-and-extend ledger 'th (intern (format nil "~A~D" prefix i))
                                      (list (list 0 concl :th (list prev))
                                            (list 1 concl :th (list prev))))))
    ledger))

(defun doubling-goal (n)
  "A proof citing the last entry of a doubling chain of length N."
  `((0 (.to A (.to B A)) :th (,(intern (format nil "THDBL~D" (1- n)))))))

(defun test-derived-entry-memoization ()
  "A chain shallow enough to check without the cache gives the same verdict
both ways; one of 2^60 naive steps is checked with it."
  (let ((ledger (build-doubling-chain 16)))
    (expect "memoization changes no verdict: same doubling-chain, on vs off"
            (eq (check-k-proof (doubling-goal 16) ledger)
                (let ((*memoize-citations* nil)) (check-k-proof (doubling-goal 16) ledger)))
            t))
  (expect "memoization ON: a depth utterly infeasible without it still checks out (T)"
          (check-k-proof (doubling-goal 60) (build-doubling-chain 60)) t)
  (expect "no cache outlives the check it was made for" *verdicts* nil))

(defun test-memoization-across-vocabulary-branches ()
  "Two ledgers share TH-IDENTITY but declare KK differently afterwards:
as a variable, (.eq kk kk) is a wff; as an atomic wff, it is not. A
verdict cached in one branch must not be reused in the other."
  (let* ((base (with-lemmas (fol-kernel) 'th-identity))
         (as-var (declare-variable-symbol base 'kk))
         (as-atom (declare-atomic-wff-symbol base 'kk))
         (line '((0 (.to (.eq kk kk) (.eq kk kk)) :th (th-identity)))))
    (with-verdict-cache ()
      (expect "memoized: the citation holds where kk is a variable"
              (check-k-proof line as-var) t)
      (expect "Attack: ... and that cached verdict is not reused where kk is an atomic wff"
              (check-k-proof line as-atom) nil))))

(defun test-memoization-policy ()
  "Only entries free of side conditions are memoized; one that is not is
re-verified in full at each citation, its side-condition-free parts
still coming from the cache."
  (let* ((l (check-and-extend (fol-kernel) 'th 'memo-free '((0 (.to A (.to B A)) :axiom (II.1)))))
         (l (check-and-extend l 'th 'memo-gen '((0 (.to A (.to B A)) :th (memo-free))
                                                (1 (.forall v0 (.to A (.to B A))) :ir (Gen 0 v0)))))
         (l (check-and-extend l 'th 'memo-iii1 '((0 (.to (.forall v0 (.eq v0 v0)) (.eq v1 v1)) :axiom (III.1 v1)))))
         (l (with-lemmas l 'memo-ded))
         (free (lambda (name) (entry-memoizable (first (derived-entries name l))))))
    (expect "a theorem from II.1 and MP alone is free of side conditions"
            (funcall free 'memo-free) t)
    (expect "a hypothesis discharged through :assumption alone is free of side conditions"
            (funcall free 'memo-ded) t)
    (expect "a theorem using Gen (x not free in the open hypotheses) is not"
            (funcall free 'memo-gen) nil)
    (expect "a theorem using III.1 (t substitutable for x) is not"
            (funcall free 'memo-iii1) nil)
    (let ((goal '((0 (.forall v0 (.to A (.to B A))) :th (memo-gen)))))
      (with-verdict-cache ()
        (expect "citing it with the cache on: accepted" (check-k-proof goal l) t)
        (let ((cached (loop for answers being the hash-values of *verdicts*
                            append (loop for (question) in answers
                                         for e = (find-if #'entry-p question)
                                         when (and e (derived-kind-p (entry-kind e)))
                                           collect (entry-rule-name e)))))
          (expect "... its side-condition-free part, MEMO-FREE, was cached"
                  (member 'memo-free cached) t)
          (expect "... but MEMO-GEN itself, with its Gen, was not: it is re-verified each time"
                  (member 'memo-gen cached) nil)))
      (let ((*memoize-citations* nil))
        (expect "... and the verdict is the same with the cache off"
                (check-k-proof goal l) t))
      (let ((*memoize-citations* :all))
        (expect "... and with everything remembered" (check-k-proof goal l) t)))))

(defun test-remembered-formation ()
  "Whether an expression is a wff is remembered too, but not where that can
depend on the open hypotheses."
  (let* ((l (fol-kernel))
         (odd (bootstrap-kernel-from-spec
               '((:wff-formation wff_odd? ((var? ?x) (@not-free-in-dependencies? ?x)) (wff? (odd ?x))))
               :ledger l))
         (line '(.to (odd v0) (.to (odd v0) (odd v0)))))
    (expect "a formation rule with an @-condition: what is a wff is not remembered"
            (and (vocabulary-plain-p (ledger-vocabulary l)) (not (vocabulary-plain-p (ledger-vocabulary odd))))
            t)
    (with-verdict-cache ()
      (expect "(odd v0) is a wff while v0 is free in no hypothesis"
              (check-k-proof `((0 ,line :axiom (II.1))) odd) t)
      (expect "Attack: ... and not after one about v0 is assumed, though it was a wff before -- must reject"
              (check-k-proof `((0 (.eq v0 v0) :hyp nil) (1 ,line :axiom (II.1))) odd) nil))
    (expect "trees that differ only deep inside have different hashes"
            (= (tree-hash '(a (b (c (d (e (f (g 1)))))))) (tree-hash '(a (b (c (d (e (f (g 2)))))))))
            nil)
    (expect "... and questions with the same hash are still told apart"
            (let* ((*verdicts* (make-hash-table)) (one '(q 1)) (two '(q 2)))
              (push (cons two :wrong) (gethash (tree-hash one) *verdicts*))
              (eq (remembered one (lambda () :right)) :right))
            t)))

(defun run-derived-entry-memoization-self-tests ()
  "The verdict cache (memoization.lisp)."
  (test-derived-entry-memoization)
  (test-memoization-across-vocabulary-branches)
  (test-memoization-policy)
  (test-remembered-formation)
  (format t "~%Derived-entry memoization self-tests complete.~%"))
