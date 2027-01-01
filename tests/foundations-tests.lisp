;;;; foundations-tests.lisp -- what a theorem rests on, and the record of it
;;;; Part of the ledger-kernel/tests system (see ledger-kernel.asd).

(in-package :ledger-kernel)

(defun with-changed-directive (specs old new)
  "SPECS with the directive OLD replaced by NEW (removed if NIL)."
  (loop for directive in specs
        if (not (equal (second directive) old)) collect directive
          else if new collect new))

(defun peano-variant (old new)
  "Peano arithmetic up to the order, its directive named OLD changed to NEW,
and the modules 01 to 03."
  (apply #'with-modules
         (bootstrap-kernel-from-spec
          (with-changed-directive
           (loop for file in (subseq (theory-files "peano") 0 7)
                 append (read-system-spec-from-file (library-file file)))
           old new))
         '("01-propositional-core.ledger" "02-predicate-core.ledger" "03-equality-core.ledger")))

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

(defun test-foundations (zf)
  (expect "the identity law rests on II.1, II.2 and MP, which its expansion uses"
          (null (set-exclusive-or (foundations 'th-identity zf) '(ii.1 ii.2 mp))) t)
  (expect "the empty set's uniqueness rests on Extensionality and not on Separation"
          (let ((f (foundations 'th-zf-empty-unique zf)))
            (and (member 'zf-extensionality f) (not (member 'zf-separation f))))
          t))

(defun test-library-records ()
  (expect "every library .ledger file carries a record"
          (loop for theory in *theories*
                always (loop for file in (third theory)
                             always (or (string= (pathname-type file) "system")
                                        (eq :rests-on (caar (read-forms-from-file (library-file file)))))))
          t)
  (let ((arithmetic (library-path "04-peano-arithmetic.ledger")))
    (flet ((load-on (ledger) (load-error (lambda () (load-file arithmetic ledger)))))
      (expect "04-peano-arithmetic.ledger loads on Peano arithmetic"
              (load-on (peano-variant nil nil)) nil)
      (expect "... and with an axiom added that it does not use"
              (load-on (bootstrap-kernel-from-spec '((:axiom extra nil (nil (.eq zero (S zero)))))
                                                   :ledger (peano-variant nil nil)))
              nil)
      (expect "Attack: ... but not where P4 says more than it did, though every proof still checks"
              (let ((ledger (peano-variant 'p4 '(:axiom P4 ((term? ?x) (term? ?y)) (nil (.eq ?x ?y))))))
                (and (not (load-error (lambda ()
                                        (ledger-from-commands (rest (read-forms-from-file arithmetic))
                                                              :ledger ledger))))
                     (search "different system" (load-on ledger))))
              t)
      (expect "Attack: ... nor where a second axiom P4 stands beside the first"
              (load-on (bootstrap-kernel-from-spec '((:axiom P4 nil (nil (.eq zero (S zero)))))
                                                   :ledger (peano-variant nil nil)))
              t)
      (expect "... nor where P4 is missing, and the error says so"
              (search "axiom p4" (load-on (peano-variant 'p4 nil))) t)))
  (expect "Attack: the order's file where <= means something else, though it only unfolds it -- must error"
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

(defun test-saved-record (zf)
  (let ((path "/tmp/ledger-kernel-self-test-record.ledger"))
    (unwind-protect
         (progn
           (write-ledger-to-file zf path)
           (expect "a saved ledger starts with its record"
                   (eq :rests-on (caar (read-forms-from-file path))) t)
           (expect "... which is checked when it is loaded again"
                   (equal (ledger-commands (load-file path (load-files
                                                            (mapcar #'library-file
                                                                    (subseq (theory-files "zf") 0 6)))))
                          (ledger-commands zf))
                   t))
      (ignore-errors (delete-file path)))))

(defun run-foundations-self-tests ()
  "Foundations and records (foundations.lisp)."
  (let ((zf (load-theory "zf")))
    (test-sha256)
    (test-foundations zf)
    (test-library-records)
    (test-false-records (fol-kernel))
    (test-saved-record zf))
  (format t "~%Foundations self-tests complete.~%"))
