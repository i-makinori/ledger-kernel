;;;; deduction-tests.lisp -- the Deduction Theorem carried out by prover/
;;;; Part of the ledger-kernel system (see ledger-kernel.asd).

(in-package :ledger-kernel)

(defun test-deduction-theorem-direct (ledger)
  "CHECK-AND-EXTEND-BY-DEDUCTION end to end: a discharge through MP,
and one where Gen generalizes a variable of H before H is introduced. Grows
the ledger by two entries."
  (let* ((mp-proof '((0 A :hyp nil)
                      (1 (.to A B) :hyp nil)
                      (2 B :ir (MP 1 0))))
         (ledger (extend-by-deduction ledger 'th-direct-mp-demo '(.to A B) mp-proof)))
    (expect "TH-DIRECT-MP-DEMO is a real, re-citable ledger theorem (citing Gamma=A as C)"
            (check-k-proof '((0 C :hyp nil)
                              (1 (.to (.to C D) D) :th (th-direct-mp-demo 0)))
                            ledger)
            t)
    (expect "Attack: citing it with mismatched C<>D halves -- must reject"
            (check-k-proof '((0 C :hyp nil)
                              (1 (.to (.to C D) E) :th (th-direct-mp-demo 0)))
                            ledger)
            nil)
    (expect "Attack (regression for the earlier caught bug): omitting the ~
             required Gamma premise (A) entirely -- must reject, since ~
             (.to (.to C D) D) is NOT a tautology on its own"
            (check-k-proof '((0 (.to (.to C D) D) :th (th-direct-mp-demo))) ledger)
            nil)
    (expect "the entry holds a proof of Gamma |- H -> PHI with H discharged"
            (let ((proof (second (entry-payload (first (derived-entries 'th-direct-mp-demo ledger))))))
              (and (equal (proof-hypotheses proof) '(A))
                   (equal (proof-conclusion proof) '(.to (.to A B) B))))
            t)
    ;; H = (v0 = v1). Line 1 generalizes v0, legally: H is not open yet.
    ;; The line does not depend on H, so it is kept and not rewritten.
    (let* ((h '(.eq v0 v1))
           (edge-proof '((0 (.eq v4 v1) :hyp nil)
                         (1 (.forall v0 (.eq v4 v1)) :ir (Gen 0 v0))
                         (2 (.eq v0 v1) :hyp nil)
                         (3 (.to (.forall v0 (.eq v4 v1)) (.eq v4 v1)) :axiom (III.1 v4))
                         (4 (.eq v4 v1) :ir (MP 3 1)))))
      (expect "Sanity: the edge-case proof itself checks (Gamma,H |- PHI)"
              (check-k-proof edge-proof ledger) t)
      (let ((ledger (extend-by-deduction ledger 'th-edge-case-fixed h edge-proof)))
        (expect "CHECK-AND-EXTEND-BY-DEDUCTION correctly admits it (citing Gamma=(.eq v4 v1))"
                (check-k-proof '((0 (.eq v4 v1) :hyp nil)
                                  (1 (.to (.eq v0 v1) (.eq v4 v1)) :th (th-edge-case-fixed 0)))
                                ledger)
                t)
        ledger))))

;;; --- The rules by which it is carried out -------------------------------

(defun fol-spec-variant (&key (unrestricted-gen nil) (extra nil))
  "A ledger from the base system's directives (BASE-SYSTEM-SPEC), changed:
UNRESTRICTED-GEN replaces Gen by one without its open-hypothesis
restriction, and EXTRA directives are appended."
  (let ((spec (base-system-spec)))
    (when unrestricted-gen
      (setf spec (with-changed-directive
                  spec 'gen '(:irule Gen ((var? ?x) (wff? ?A)) ((?A) (?x) :=> (.forall ?x ?A))))))
    (bootstrap-kernel-from-spec (append spec extra))))

(defun test-deduction-rules ()
  "A hypothesis is discharged only when every line of the proof is covered by
a case of the .deduction file."
  (flet ((admitted-p (thunk)
           (handler-case (progn (funcall thunk) t) (error () nil))))
    (expect "the kernel alone does not know the command :TH-DED"
            (commands-refused-p '((:th-ded id a ((0 a :hyp nil)))) (fol-kernel)) t)
    (expect "... nor a system directive (:meta-theorem ...)"
            (spec-refused-p '((:meta-theorem deduction)) (fol-kernel)) t)
    (expect "without a .deduction file nothing can be discharged"
            (admitted-p (lambda ()
                          (check-and-extend-by-deduction (fol-kernel) (make-deduction-rules)
                                                         'th-id-no-dt 'a '((0 a :hyp nil)))))
            nil)
    (let ((loose (fol-spec-variant :unrestricted-gen t))
          (proof '((0 (.eq v0 v1) :hyp nil)
                   (1 (.forall v0 (.eq v0 v1)) :ir (Gen 0 v0)))))
      (expect "with an unrestricted Gen, v0 = v1 |- forall v0 (v0 = v1) is a valid proof line by line"
              (check-k-proof proof loose) t)
      (expect "Attack: ... but its discharge, v0 = v1 -> forall v0 (v0 = v1), is refused by the Gen case"
              (admitted-p (lambda () (extend-by-deduction loose 'th-bad-gen '(.eq v0 v1) proof)))
              nil)
      (expect "Gen of a line that does not depend on H is covered by :independent, even with v1 free in H"
              (admitted-p (lambda ()
                            (extend-by-deduction
                             loose 'th-gen-indep '(.eq v1 v2)
                             '((0 (.eq v1 v1) :axiom (IV.1))
                               (1 (.forall v1 (.eq v1 v1)) :ir (Gen 0 v1))
                               (2 (.eq v1 v2) :hyp nil)
                               (3 (.to (.forall v1 (.eq v1 v1)) (.to (.eq v1 v2) (.forall v1 (.eq v1 v1)))) :axiom (II.1))
                               (4 (.to (.eq v1 v2) (.forall v1 (.eq v1 v1))) :ir (MP 3 1))
                               (5 (.forall v1 (.eq v1 v1)) :ir (MP 4 2))))))
              t))
    ;; An irule with no case: usable in proofs, but no line made by it from H
    ;; can be discharged -- directly or through a cited theorem.
    (let* ((l (fol-spec-variant :extra '((:irule DUP ((wff? ?A) (wff? ?B)) ((?A) nil :=> (.to ?B ?A))))))
           (l (check-and-extend l 'th 'th-dup '((0 A :hyp nil) (1 (.to C A) :ir (DUP 0))))))
      (expect "an irule without a case is usable in an ordinary proof"
              (check-k-proof '((0 B :hyp nil) (1 (.to C B) :ir (DUP 0))) l) t)
      (expect "Attack: discharging H through an irule with no case -- refused"
              (admitted-p (lambda ()
                            (extend-by-deduction
                             l 'th-dup-direct 'b '((0 B :hyp nil) (1 (.to C B) :ir (DUP 0))))))
              nil)
      (expect "Attack: ... and through a theorem whose proof uses it -- refused"
              (admitted-p (lambda ()
                            (extend-by-deduction
                             l 'th-dup-cited 'b '((0 B :hyp nil) (1 (.to C B) :th (th-dup 0))))))
              nil)
      (expect "a theorem whose implication cannot be derived is kept without one"
              (let ((l2 (replay-source '((:th th-dup-2 ((0 A :hyp nil) (1 (.to C A) :ir (DUP 0))))) l
                                       *fol-deduction-rules*)))
                (= (ledger-count l2) (1+ (ledger-count l))))
              t)
      (expect "the same theorem cited from a line that does not depend on H is fine"
              (admitted-p (lambda ()
                            (extend-by-deduction
                             l 'th-dup-indep 'b '((0 A :hyp nil) (1 (.to C A) :th (th-dup 0)) (2 B :hyp nil)))))
              t))
    (flet ((refused-p (&rest clauses)
             (not (admitted-p (lambda ()
                                (add-deduction-clauses *fol-deduction-rules* clauses (fol-kernel)))))))
      (expect "the :DISCHARGE writes H -> PHI as (.to H PHI)"
              (equal (discharge-formula 'a 'b *fol-deduction-rules*) '(.to a b)) t)
      (expect "Attack: a second :DISCHARGE -- must error"
              (refused-p '(:discharge (@vdash ?H ?A) (.to ?A ?H))) t)
      (expect "Attack: an unknown clause -- must error" (refused-p '(:cut-elimination)) t)
      (expect "Attack: a case without a proof -- must error"
              (refused-p '(:case DUP ((wff? ?H) (wff? ?A)) (((@vdash ?H ?A)) nil :=> (@vdash ?H ?A))))
              t)
      (expect "Attack: a case using a side condition the system does not declare -- must error"
              (refused-p '(:case DUP ((@substitutes? ?x ?t ?H ?A)) (((@vdash ?H ?A)) nil :=> (@vdash ?H ?A))
                           (:proof ((1 (.to ?H ?A) :ir (DUP :premise-0))))))
              t))))

(defun test-deduction-expansion ()
  "What is admitted is an ordinary proof of Gamma |- H -> PHI, which the
kernel checks."
  (let* ((l (classical-logic-ledger (fol-kernel)))
         (l (extend-by-deduction
             l 'th-exp-test '(.forall v0 (.eq v0 v1))
             '((0 (.eq v2 v2) :hyp nil)
               (1 (.forall v0 (.eq v0 v1)) :hyp nil)
               (2 (.to (.forall v0 (.eq v0 v1)) (.eq v3 v1)) :axiom (III.1 v3))
               (3 (.eq v3 v1) :ir (MP 2 1))
               (4 (.forall v3 (.eq v3 v1)) :ir (Gen 3 v3))
               (5 (.to (.eq v3 v1) (.neg (.neg (.eq v3 v1)))) :th (th-dneg-intro))
               (6 (.neg (.neg (.eq v3 v1))) :ir (MP 5 3)))))
         (e (first (derived-entries 'th-exp-test l)))
         (expanded (second (entry-payload e))))
    (expect "the theorem's payload is an ordinary proof of Gamma |- H -> PHI ..."
            (and (%check-k-proof expanded (entries-upto (entry-k e) l))
                 (equal (proof-conclusion expanded)
                        (named->db '(.to (.forall v0 (.eq v0 v1)) (.neg (.neg (.eq v3 v1)))) l)))
            t)
    (expect "... whose only hypothesis is Gamma, H discharged"
            (equal (proof-hypotheses expanded) (list (named->db '(.eq v2 v2) l))) t)
    (expect "... and it derives no formula twice"
            (distinct-p (mapcar (lambda (line) (prin1-to-string (line-formula line))) expanded)) t)
    (expect "... and it is saved as that proof"
            (let ((saved (entry-command e)))
              (and (eq (first saved) :th)
                   (commands-refused-p (list saved) l)            ; the name is taken
                   (not (commands-refused-p (list saved) (classical-logic-ledger (fol-kernel))))))
            t))
  ;; A cited theorem's inner variable v0 is also free in an open hypothesis.
  (let* ((l (check-and-extend (fol-kernel) 'th 'vacuous
                              '((0 a :hyp nil) (1 (.forall v0 a) :ir (Gen 0 v0)))))
         (proof '((0 (.eq v0 v3) :hyp nil)
                  (1 (.eq v1 v2) :hyp nil)
                  (2 (.forall v0 (.eq v1 v2)) :th (vacuous 1)))))
    (expect "an inner variable of a cited theorem does not clash with Gamma"
            (source-refused-p `((:th-ded inner-1 (.eq v1 v2) ,proof)) l) nil)
    (expect "... nor with H"
            (source-refused-p '((:th-ded inner-2 (.eq v0 v3)
                                   ((0 (.to (.eq v0 v3) (.eq v1 v2)) :hyp nil)
                                    (1 (.eq v0 v3) :hyp nil)
                                    (2 (.eq v1 v2) :ir (MP 0 1))
                                    (3 (.forall v0 (.eq v1 v2)) :th (vacuous 2)))))
                                l)
            nil)
    (expect "Attack: discharging v0 = v1 from forall v0. v0 = v1 through a citation -- must error"
            (source-refused-p '((:th-ded bad (.eq v0 v1)
                                   ((0 (.eq v0 v1) :hyp nil) (1 (.forall v0 (.eq v0 v1)) :th (vacuous 0)))))
                                l)
            t))
  ;; An inference law cited from lines that depend on H: its implication.
  (let* ((l (check-and-extend (fol-kernel) 'th 'law
                              '((0 (.to a b) :hyp nil) (1 a :hyp nil) (2 a :hyp nil) (3 b :ir (MP 0 1)))))
         (commands `((:th-ded via-law (.eq v0 v1)
                      ((0 (.to (.eq v0 v1) c) :hyp nil) (1 (.eq v0 v1) :hyp nil)
                       (2 c :th (law 0 1 1))))))
         (l2 (replay-source commands l *fol-deduction-rules*))
         (implication (first (derived-entries '|LAW/IMP| l2)))
         (proof (second (entry-payload (first (derived-entries 'via-law l2))))))
    (expect "the implication of a cited inference law is a theorem of the ledger"
            (and implication
                 (null (proof-hypotheses (second (entry-payload implication))))
                 (equal (proof-conclusion (second (entry-payload implication)))
                        '(.to (.to a b) (.to a b))))
            t)
    (expect "... and it is cited in place of the law, whose proof is not written out"
            (and (find '|LAW/IMP| proof :key (lambda (line) (car (line-by line))))
                 (notany (lambda (line) (eq (car (line-by line)) 'law)) proof))
            t)
    (expect "... made once"
            (= (count '|LAW/IMP| (ledger-entries (replay-source (subst 'via-law-2 'via-law commands) l2
                                                                *fol-deduction-rules*))
                      :key (lambda (e) (and (derived-kind-p (entry-kind e)) (entry-rule-name e))))
               1)
            t)
    (expect "... and the kernel rebuilds all of it from the saved commands"
            (= (ledger-count (ledger-from-commands (ledger-commands l2) :ledger (fol-kernel)))
               (ledger-count l2))
            t)
    (expect "Attack: another theorem already has the implication's name -- must error"
            (source-refused-p (cons '(:th |LAW/IMP| ((0 (.eq v0 v0) :axiom (IV.1)))) commands) l) t)
    (expect "a theorem of a .proof file is followed by its implication"
            (let ((l3 (replay-source '((:th law-2 ((0 (.to a b) :hyp nil) (1 a :hyp nil) (2 b :ir (MP 0 1)))))
                                     l *fol-deduction-rules*)))
              (equal (mapcar #'entry-rule-name (last (ledger-entries l3) 2)) '(law-2 |LAW-2/IMP|)))
            t))
  (let ((l (fol-kernel)))
    (expect "the conclusion may be H itself, with another hypothesis after it"
            (source-refused-p '((:th-ded last-is-h a ((0 a :hyp nil) (1 b :hyp nil) (2 a :th (self 0)))))
                                (check-and-extend l 'th 'self '((0 a :hyp nil))))
            nil)
    (expect "the discharged formula may itself be one of the hypotheses"
            (source-refused-p '((:th-ded flip a ((0 a :hyp nil) (1 (.to a c) :hyp nil) (2 c :ir (MP 1 0))))) l)
            nil))
  ;; A wrong template: MP's written with II.1 in place of II.2.
  (expect "Attack: a wrong proof in a case -- the discharge must error"
          (source-refused-p '((:th-ded th-exp-bad a
                               ((0 (.to a b) :hyp nil) (1 a :hyp nil) (2 b :ir (MP 0 1)))))
                            (fol-kernel)
                            (fol-deduction-rules
                             (subst '(II.1) '(II.2)
                                    (read-forms-from-file (library-path "00-classical-logic.deduction"))
                                    :test #'equal)))
          t)
  ;; Nothing in deduction.lisp is trusted.
  (let ((original (symbol-function 'expand-deduction)))
    (unwind-protect
         (loop for (what proof) in '(("a proof of something else" ((1 (.to a (.to b a)) :axiom (II.1))))
                                     ("a false proof of it" ((1 (.to a b) :axiom (II.1))))
                                     ("one that leaves H open" ((1 (.to a b) :hyp nil))))
               do (setf (symbol-function 'expand-deduction)
                        (let ((proof proof)) (lambda (&rest args) (declare (ignore args)) proof)))
                  (expect (format nil "broken expansion returning ~A: refused" what)
                          (source-refused-p '((:th-ded broken a ((0 a :hyp nil) (1 b :hyp nil)))) (fol-kernel))
                          t))
      (setf (symbol-function 'expand-deduction) original))))

(defun test-library-is-made-from-its-sources ()
  "The .ledger files of the library are what the .proof files make now."
  (loop for (file . commands) in (compile-library)
        do (expect (format nil "~A is up to date (tools/build-library.lisp)" file)
                   (string= (ledger-file-text file commands)
                            (uiop:read-file-string (library-file file)))
                   t)))
