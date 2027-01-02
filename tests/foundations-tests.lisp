;;;; foundations-tests.lisp -- what a theorem rests on, and the record of it
;;;; Part of the ledger-kernel/tests system (see ledger-kernel.asd).

(in-package :ledger-kernel)

(defun with-changed-directive (specs old new)
  "SPECS with the directive OLD replaced by NEW (removed if NIL)."
  (loop for directive in specs
        if (not (equal (second directive) old)) collect directive
          else if new collect new))

(defun peano-variant (old new)
  "Peano arithmetic, its directive named OLD changed to NEW."
  (bootstrap-kernel-from-spec
   (with-changed-directive
    (mapcan #'read-system-spec-from-file
            (mapcar #'system-file (append *foundation-systems*
                                          '("00-peano-arithmetic.system" "00-peano-order.system")))) old new)))

(defun load-error (thunk)
  "The message of the error THUNK signals, or NIL."
  (handler-case (progn (funcall thunk) nil) (error (e) (princ-to-string e))))

(defun test-sha256 ()
  (expect "SHA-256 of the standard's examples"
          (and (equal (sha256 "") "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
               (equal (sha256 "abc") "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
               (equal (sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
                      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"))
          t))

(defun test-foundations (ledger)
  (expect "the identity law rests on II.1, II.2 and MP, which its proof uses"
          (null (set-exclusive-or (foundations 'th-identity ledger) '(ii.1 ii.2 mp))) t)
  (expect "... and exists-introduction on III.1 as well, through the theorems it cites"
          (let ((f (foundations 'th-exists-intro ledger)))
            (and (member 'iii.1 f) (member 'ii.3 f) (not (member 'iv.1 f))))
          t))

(defun test-record-on-changed-system ()
  (let* ((original (peano-variant nil nil))
         (commands '((:th s-injective ((0 (.to (.eq (S v0) (S v1)) (.eq v0 v1)) :axiom (P2))))
                     (:th add-succ ((0 (.eq (+ v0 (S v1)) (S (+ v0 v1))) :axiom (P5))))))
         (loaded (ledger-from-commands commands :ledger original))
         (saved (cons (module-record (last (ledger-entries loaded) 2) loaded) commands)))
    (flet ((load-on (ledger) (load-error (lambda () (ledger-from-commands saved :ledger ledger)))))
      (expect "a file of arithmetic loads on Peano arithmetic" (load-on original) nil)
      (expect "... and with an axiom added that it does not use"
              (load-on (bootstrap-kernel-from-spec '((:axiom extra nil (nil (.eq zero (S zero)))))
                                                   :ledger original))
              nil)
      (expect "Attack: ... but not where P5 says more than it did, though every proof still checks"
              (let ((ledger (peano-variant 'p5 '(:axiom P5 ((term? ?x) (term? ?y)) (nil (.eq ?x ?y))))))
                (and (not (commands-refused-p commands ledger))
                     (search "different system" (load-on ledger))))
              t)
      (expect "Attack: ... nor where a second axiom P5 stands beside the first"
              (load-on (bootstrap-kernel-from-spec '((:axiom P5 nil (nil (.eq zero (S zero)))))
                                                   :ledger original))
              t)
      (expect "... nor where P5 is missing, and the error says so"
              (search "axiom p5" (load-on (peano-variant 'p5 nil))) t)))  (expect "Attack: the order's file where <= means something else, though it only unfolds it -- must error"
          (let ((ledger (peano-variant '(.le ?s ?t) '(:abbreviation (.le ?s ?t) (.exists ?z (.eq (+ ?t ?z) ?s)))))
                (original (peano-variant nil nil))
                (command '(:th le-self ((0 (.to (.le v0 v1) (.to a (.le v0 v1))) :axiom (II.1))))))
            (let* ((with (ledger-from-commands (list command) :ledger original))
                   (record (module-record (last (ledger-entries with)) with)))
              (and (not (commands-refused-p (list record command) original))
                   (not (commands-refused-p (list command) ledger))
                   (commands-refused-p (list record command) ledger))))
          t))

(defun test-false-records (ledger)
  (let* ((command '(:th k ((0 (.to a (.to b a)) :axiom (II.1)))))
         (loaded (ledger-from-commands (list command) :ledger ledger))
         (record (module-record (last (ledger-entries loaded)) loaded)))
    (expect "a true record is accepted" (commands-refused-p (list record command) ledger) nil)
    (expect "Attack: a record that leaves out an axiom the file uses -- must error"
            (commands-refused-p (list (make-record (remove 'axiom (recorded-entries record ledger)
                                                           :key #'entry-kind))
                                      command)
                                ledger)
            t)
    (expect "Attack: a record naming an axiom the file does not use -- must error"
            (commands-refused-p (list (make-record (append (entries-named 'ii.3 '(axiom) ledger)
                                                           (recorded-entries record ledger)))
                                      command)
                                ledger)
            t)
    (expect "Attack: a record with another hash -- must error"
            (commands-refused-p (list (list :rests-on (sha256 "") (third record)) command) ledger) t)
    (expect "Attack: a record that is not the first command -- must error"
            (commands-refused-p (list command record) ledger) t)
    (expect "Attack: a malformed record -- must error"
            (every (lambda (r) (commands-refused-p (list r command) ledger))
                   '((:rests-on) (:rests-on "x" 1) (:rests-on "x" (axiom)) (:rests-on "x" ((axiom . 1)))))
            t)))

(defun test-theories ()
  "A library is a directory of theories, each with its own .system and .ledger
files; the kernel has none built in."
  (let ((library (uiop:ensure-directory-pathname
                  (format nil "/tmp/ledger-kernel-self-test-library-~D/" (random 1000000 (make-random-state t))))))
    (unwind-protect
         (labels ((write-file (name text)
                    (with-open-file (out (ensure-directories-exist (merge-pathnames name library))
                                         :direction :output :if-exists :supersede)
                      (write-string text out)))
                  (theory (id uses files)
                    (write-file (format nil "theories/~A/theory.sexp" id)
                                (format nil "(:theory \"~A\" :uses ~S :files ~S)" id uses files)))
                  (refused-p (id) (and (load-error (lambda () (load-theory id library))) t)))
           (write-file "theories/base/base.system"
                       "(:wff-formation wff_to? ((wff? ?A) (wff? ?B)) (wff? (.to ?A ?B)))
                        (:irule MP ((wff? ?A) (wff? ?B)) (((.to ?A ?B) ?A) nil :=> ?B))
                        (:axiom K ((wff? ?A) (wff? ?B)) (nil (.to ?A (.to ?B ?A))))")
           (write-file "theories/base/base.ledger" "(:th k-th ((0 (.to a (.to b a)) :axiom (k))))")
           (theory "base" nil '("base.system" "base.ledger"))
           (write-file "theories/more/more.system" "(:axiom PEIRCE ((wff? ?A) (wff? ?B))
                                                     (nil (.to (.to (.to ?A ?B) ?A) ?A)))")
           (write-file "theories/more/more.ledger"
                       "(:th p-th ((0 (.to (.to (.to a b) a) a) :axiom (peirce)) (1 (.to a (.to b a)) :th (k-th))))")
           (theory "more" '("base") '("more.system" "more.ledger"))
           (theory "both" '("base" "more") nil)
           (let ((more (load-theory "more" library)))
             (expect "a theory of the library brings its own logic, and is built on another"
                     (and (derived-entries 'p-th more) (derived-entries 'k-th more) t) t)
             (expect "... whose axioms it does not change"
                     (entries-named 'peirce '(axiom) (load-theory "base" library)) nil)
             (expect "FOUNDATIONS tells which axioms of either a theorem rests on"
                     (null (set-exclusive-or (foundations 'p-th more) '(peirce k))) t))
           (expect "a theory reached in two ways is loaded once"
                   (mapcar #'theory-id (theory-with-uses "both" library)) '("base" "more" "both"))
           (expect "the theories of a library are its directories"
                   (equal (theory-ids library) '("base" "both" "more")) t)
           (write-file "theories/more/more.ledger" "(:axiom EVIL nil (nil a))")
           (expect "Attack: an axiom in a .ledger file, which is to be checked and not believed -- must error"
                   (refused-p "more") t)
           (theory "x" '("y") nil) (theory "y" '("x") nil)
           (expect "theories that use each other are refused" (refused-p "x") t)
           (theory "z" nil '("../base/base.system"))
           (expect "a theory cannot take a file from another's directory" (refused-p "z") t)
           (write-file "theories/w/theory.sexp" "(:theory \"w\" :uses () :files #.(list))")
           (expect "Attack: code in theory.sexp -- must error" (refused-p "w") t)
           (expect "a theory that is not there is an error" (refused-p "nothing") t))
      (uiop:delete-directory-tree library :validate t :if-does-not-exist :ignore))))

(defun test-saved-record (ledger)
  (let ((path "/tmp/ledger-kernel-self-test-record.ledger"))
    (unwind-protect
         (progn
           (write-ledger-to-file ledger path)
           (expect "a saved ledger starts with its record"
                   (eq :rests-on (caar (read-forms-from-file path))) t)
           (expect "... which is checked when it is loaded again"
                   (equal (ledger-commands (load-file path (fol-kernel))) (ledger-commands ledger))
                   t))
      (ignore-errors (delete-file path)))))

(defun run-foundations-self-tests ()
  "Foundations and records (foundations.lisp)."
  (let ((ledger (logic-ledger (fol-kernel))))
    (test-sha256)
    (test-theories)
    (test-foundations ledger)
    (test-record-on-changed-system)
    (test-false-records (fol-kernel))
    (test-saved-record ledger))
  (format t "~%Foundations self-tests complete.~%"))
