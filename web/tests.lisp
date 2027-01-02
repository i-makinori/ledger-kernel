;;;; tests.lisp -- ledger-kernel/web/tests: the renderer and the JSON API
;;;; (no HTTP involved). Run with (asdf:test-system :ledger-kernel/web).

(in-package :ledger-kernel)

(defun test-web-render (zf)
  (let ((l (world-ledger zf)))
    (flet ((r (f) (render-formula f l)))
      (expect "render: not-in and nested quantifiers"
              (string= (r '(.exists v1 (.forall v2 (.neg (.in v2 v1))))) "∃v₁ ∀v₂ v₂ ∉ v₁") t)
      (expect "render: a quantifier as an operand of → is parenthesised"
              (string= (r '(.to (.forall v2 (.neg (.in v2 v1))) (.eq v1 v3))) "(∀v₂ v₂ ∉ v₁) → v₁ = v₃") t)
      (expect "render: → is right-associative, and ∧ binds tighter than ↔"
              (string= (r '(.iff (.and a b) (.to a (.to b c)))) "A ∧ B ↔ A → B → C") t)
      (expect "render: a left-nested → keeps its parentheses"
              (string= (r '(.to (.to a b) c)) "(A → B) → C") t)
      (expect "render: ∅, ≠, predicate schemas, ∃!"
              (string= (r '(.exists1 v0 (.and (p v0) (.neg (.eq v0 (empty)))))) "∃!v₀(P(v₀) ∧ v₀ ≠ ∅)") t)
      (expect "render: arithmetic terms keep only the parentheses they need"
              (string= (r '(.eq (* (+ v0 v1) (s zero)) (s (+ v0 zero)))) "(v₀ + v₁) · S(0) = S(v₀ + 0)") t)
      (expect "render: order relations"
              (string= (r '(.to (.le v0 v1) (.lt v0 (s v1)))) "v₀ ≤ v₁ → v₀ < S(v₁)") t)
      (expect "render: substitution in schemas as A[t/x]"
              (string= (r '(.to (.forall ?x ?a) (@subst ?x ?t ?a))) "(∀?X ?A) → ?A[?T/?X]") t)
      (expect "render: names that differ only in case are told apart"
              (and (string= (r '(one)) "one()") (string= (r '(|one|)) "|one|()")
                   (string= (r '|v0|) "|v0|"))
              t)
      (expect "render: a name that looks like a formula, a number or another letter is not shown as one"
              (and (string= (r '(.neg |0 = S(0)|)) "¬|0 = S(0)|") (string= (r '|0|) "|0|")
                   (string= (r (intern (string (code-char #x391)) :ledger-kernel)) "|\\u{391}|"))
              t)
      (expect "render: malformed input falls back to the S-expression"
              (stringp (r '(.to a))) t))))

(defun test-web-api (zf)
  (let* ((entries (api-entries zf))
         (e (find "th-zf-empty-exists" entries :key (lambda (h) (gethash "name" h)) :test #'string=))
         (detail (api-entry zf (gethash "k" e)))
         (proof (gethash "proof" detail)))
    (expect "api-entries lists every entry of the world"
            (= (length entries) (ledger-count (world-ledger zf))) t)
    (expect "api-entry: th-zf-empty-exists has its 10-line proof (with the Gen before TH-EXISTS-ELIM)" (= (length proof) 10) t)
    (expect "api-entry: line 2 is MP citing lines 1 and 0"
            (equalp (gethash "refs" (aref proof 2)) #("1" "0")) t)
    (expect "api-entry: an axiom citation links to the axiom's entry"
            (string= (gethash "kind" (gethash "cite" (aref proof 0))) "axiom") t))
  (let ((ok (api-check zf "((0 (.in v0 v1) :hyp nil)
                              (1 (.to (.in v0 v1) (.or (.in v0 v1) (.in v0 v2))) :th (th-or-intro-l))
                              (2 (.or (.in v0 v1) (.in v0 v2)) :ir (mp 1 0)))"))
        (bad (api-check zf "((0 (.in v0 v1) :hyp nil)
                               (1 (.to (.in v0 v1) (.in v0 v1)) :th (th-identity))
                               (2 (.in v0 v2) :ir (mp 1 0)))"))
        (evil (api-check zf "((0 #.(error \"boom\") :hyp nil))"))
        (junk (api-check zf "((0 (.in v0 v1)))")))
    (expect "api-check: a correct proof is accepted" (eq (gethash "ok" ok) 'yason:true) t)
    (expect "api-check: ... and says on what it rests"
            (and (string= (gethash "theory" ok) "ZF set theory")
                 (equalp (map 'vector (lambda (e) (gethash "name" e))
                              (gethash "rules" (gethash "foundations" ok)))
                         #("mp"))
                 (null (gethash "foundations" bad)))
            t)
    (expect "api-check: a wrong proof is rejected at line 2"
            (and (eq (gethash "ok" bad) 'yason:false) (equal (gethash "failedAt" bad) "2")) t)
    (expect "api-check: per-line status accepted / accepted / rejected"
            (equalp (map 'vector (lambda (l) (gethash "status" l)) (gethash "lines" bad))
                    #("accepted" "accepted" "rejected"))
            t)
    (expect "api-check: #. is never evaluated"
            (and (eq (gethash "ok" evil) 'yason:false) (search "not allowed" (gethash "error" evil))) t)
    (expect "api-check: a malformed line is reported, not checked"
            (and (eq (gethash "ok" junk) 'yason:false) (search "Line 1" (gethash "error" junk))) t)))

(defun test-web-links (zf)
  (let* ((e (find "th-zf-not-in-empty" (api-entries zf) :key (lambda (h) (gethash "name" h)) :test #'string=))
         (detail (api-entry zf (gethash "k" e)))
         (segments (gethash "segments" (gethash "conclusion" detail)))
         (linked (remove-if-not (lambda (s) (gethash "k" s)) (coerce segments 'list))))
    (flet ((target (text) (let ((s (find text linked :key (lambda (s) (gethash "t" s)) :test #'string=)))
                            (and s (ledger-entry (world-ledger zf) (gethash "k" s))))))
      (expect "links: the plain text is unchanged by linking"
              (string= (gethash "text" (gethash "conclusion" detail)) "v₀ ∉ ∅") t)
      (expect "links: the segments spell out the same text"
              (string= (apply #'concatenate 'string (map 'list (lambda (s) (gethash "t" s)) segments))
                       "v₀ ∉ ∅")
              t)
      (expect "links: v₀ goes to the variable's declaration"
              (eq (entry-kind (target "v₀")) 'variable-symbol) t)
      (expect "links: ∉ goes to the formation rule of ∈"
              (eq (entry-kind (target "∉")) 'wff?) t)
      (expect "links: ∅ goes to its abbreviation, the iota term it stands for"
              (let ((e (target "∅")))
                (and (eq (entry-kind e) 'abbreviation) (eq (entry-name e) 'empty)))
              t))
    (let* ((r (api-check zf "((0 (.forall v0 (.to (p v0) (q v0))) :hyp nil)
                                 (1 (.to (.exists v0 (p v0)) (.exists v0 (q v0))) :th (th-exists-mono-s1 0)))"))
           (line (aref (gethash "lines" r) 1)))
      (expect "links: api-check reports what each line cites"
              (let* ((cite (gethash "cite" line))
                     (cited (and cite (ledger-entry (world-ledger zf) (gethash "k" cite)))))
                (and cited (string= (symbol-name (car (entry-payload cited))) "TH-EXISTS-MONO-S1")))
              t)
      (expect "links: api-check formulas carry segments"
              (plusp (length (gethash "segments" (gethash "formula" line)))) t))
    (flet ((entry (name)
             (api-entry zf (gethash "k" (find name (api-entries zf) :key (lambda (h) (gethash "name" h))
                                                                    :test #'string=)))))
      (expect "api-entry: a theorem made from a .proof file comes with what was written there"
              (and (search "(:th-ded th-modus-tollens" (gethash "source" (entry "th-modus-tollens")))
                   (null (gethash "source" (entry "th-zf-not-in-empty"))))
              t)
      (expect "api-entry: an implication names its theorem"
              (equal (gethash "implicationOf" (entry "th-mt-step1/imp")) "th-mt-step1") t))
    (expect "links: entry summaries stay plain text (no markers)"
            (notany (lambda (h) (find (code-char 1) (gethash "text" h))) (api-entries zf)) t)))

(defun test-web-deps (zf)
  (let ((ledger (world-ledger zf)))
    (labels ((k-of (name)
               (gethash "k" (find name (api-entries zf) :key (lambda (h) (gethash "name" h)) :test #'string=)))
             (names (refs) (map 'list (lambda (r) (gethash "name" r)) refs))
             (found (name) (gethash "foundations" (api-entry zf (k-of name)))))
      (let ((exists (found "th-zf-empty-exists"))
            (unique (found "th-zf-empty-unique"))
            (not-in (found "th-zf-not-in-empty")))
        (expect "deps: the empty set's existence rests on Separation, not Extensionality"
                (let ((a (names (gethash "axioms" exists))))
                  (and (member "zf-separation" a :test #'string=)
                       (not (member "zf-extensionality" a :test #'string=))))
                t)
        (expect "deps: its uniqueness rests on Extensionality, not Separation"
                (let ((a (names (gethash "axioms" unique))))
                  (and (member "zf-extensionality" a :test #'string=)
                       (not (member "zf-separation" a :test #'string=))))
                t)
        (expect "deps: not(x in (empty)) rests on the definition EMPTY-DEF ..."
                (and (member "empty-def" (names (gethash "definitions" not-in)) :test #'string=) t) t)
        (expect "... and, through it, on both Separation and Extensionality"
                (let ((a (names (gethash "axioms" not-in))))
                  (and (member "zf-separation" a :test #'string=)
                       (member "zf-extensionality" a :test #'string=) t))
                t)
        (expect "deps: MP is among the inference rules used"
                (and (member "mp" (names (gethash "rules" exists)) :test #'string=) t) t)
        (expect "deps: discharging a hypothesis counts the axioms its expansion uses"
                (subsetp '("ii.1" "ii.2") (names (gethash "axioms" exists)) :test #'string=) t))
      (let ((used (names (gethash "usedBy" (api-entry zf (k-of "th-and-elim-r"))))))
        (expect "deps: th-and-elim-r is used by th-zf-empty-exists (through its step -s1)"
                (and (member "th-zf-empty-exists" used :test #'string=) t) t)
        (expect "deps: ... and the auxiliary step itself is not listed"
                (member "th-zf-empty-exists-s1" used :test #'string=) nil))
      (expect "deps: Separation is used, directly or not, by the empty-set theorems"
              (>= (gethash "dependents" (api-entry zf (k-of "zf-separation"))) 2) t)
      (expect "deps: axioms such as II.1 are not hidden as auxiliary entries"
              (eq (gethash "aux" (find "ii.1" (api-entries zf) :key (lambda (h) (gethash "name" h)) :test #'string=))
                  'yason:false)
              t)
      (expect "deps: every citation in every stored proof resolves to an entry"
              (let ((d (world-deps zf)))
                (every (lambda (e)
                         ;; (a definition's axiom also counts its existence and
                         ;; uniqueness theorems; only stored proofs are compared)
                         (or (null (entry-proof e ledger))
                          (= (length (gethash (entry-k e) (deps-cites d)))
                            (length (remove-duplicates
                                     (loop for (nil nil role by) in (entry-proof e ledger)
                                           unless (eq role :hyp) collect (car by)))))))
                       (ledger-entries ledger)))
              t))))

(defun test-web-static-export (worlds)
  (let* ((dir (uiop:ensure-directory-pathname
               (merge-pathnames (format nil "ledger-kernel-static-~D/" (random 1000000 (make-random-state t)))
                                (uiop:temporary-directory)))))
    (unwind-protect
         (progn
           (export-static-site dir worlds)
           (let ((index (uiop:read-file-string (merge-pathnames "index.html" dir) :external-format :utf-8))
                 (zf (uiop:read-file-string (merge-pathnames "data/zf.js" dir) :external-format :utf-8)))
             (expect "static export: index.html loads the data before the app, by relative paths"
                     (let ((d (search "src=\"data/worlds.js\"" index))
                           (a (search "src=\"app.js\"" index)))
                       (and d a (< d a) (not (search "/static/" index)) t))
                     t)
             (expect "static export: every world has its data file"
                     (every (lambda (w) (probe-file (merge-pathnames (format nil "data/~A.js" (world-id w)) dir)))
                            worlds)
                     t)
             (expect "static export: the ZF data holds the empty-set theorem's proof"
                     (and (search "th-zf-empty-exists" zf) (search "\"proof\"" zf) t)
                     t)
             (expect "static export: app.js and style.css are copied"
                     (and (probe-file (merge-pathnames "app.js" dir))
                          (probe-file (merge-pathnames "style.css" dir)) t)
                     t)))
      (uiop:delete-directory-tree dir :validate t :if-does-not-exist :ignore))))

(defun test-web-safe-read (zf)
  (flet ((rejects (text)
           (handler-case (progn (safe-read-forms text) nil)
             (safe-read-error () t))))
    (expect "safe-read: a proof made of known symbols, keywords and numbers reads as with READ"
            (equal (safe-read-forms "((0 (.to a a) :th (th-identity)) ; comment
                                      (1 (.eq v0 v0) :axiom (iv.1)))")
                   '(((0 (.to a a) :th (th-identity)) (1 (.eq v0 v0) :axiom (iv.1)))))
            t)
    (let ((name (format nil "NO-SUCH-SYMBOL-~D" (random 1000000000 (make-random-state t)))))
      (expect "safe-read: an unknown symbol is refused"
              (rejects (format nil "((0 (.eq ~A v0) :hyp nil))" name)) t)
      (expect "safe-read: ... and is not interned"
              (nth-value 1 (find-symbol name :ledger-kernel)) nil)
      (expect "api-check: an unknown symbol yields an error, and nothing is interned"
              (and (gethash "error" (api-check zf (format nil "((0 (.eq ~A v0) :hyp nil))" name)))
                   (not (nth-value 1 (find-symbol name :ledger-kernel))))
              t))
    (expect "safe-read: #. is refused" (rejects "((0 #.(+ 1 2) :hyp nil))") t)
    (expect "safe-read: strings, quote and |...| are refused"
            (and (rejects "((0 \"x\" :hyp nil))") (rejects "((0 'a :hyp nil))") (rejects "((0 |a| :hyp nil))"))
            t)
    (expect "safe-read: a token that is not spelled as a name is refused, known or not"
            (and (rejects "((0 (.eq v0 a{1}) :hyp nil))") (rejects "((<= a :hyp nil))") (rejects "((0 x^2 :hyp nil))"))
            t)
    (expect "safe-read: a lone dot is refused" (rejects "((0 . a))") t)
    (expect "safe-read: nesting beyond the limit is refused, not a stack overflow"
            (rejects (concatenate 'string (make-string 100000 :initial-element #\()
                                  (make-string 100000 :initial-element #\))))
            t)
    (expect "safe-read: an unclosed list is refused" (rejects "((0 (.eq v0 v0) :hyp nil)") t)))

(defun test-web-server (worlds)
  "The same requests a browser makes, over HTTP."
  (let* ((acceptor (start-web-server :port 0 :worlds worlds))
         (port (hunchentoot:acceptor-port acceptor)))
    (labels ((request (text)
               (let ((socket (usocket:socket-connect "127.0.0.1" port :element-type '(unsigned-byte 8))))
                 (unwind-protect
                      (let ((stream (flexi-streams:make-flexi-stream
                                     (usocket:socket-stream socket) :external-format :utf-8)))
                        (write-string text stream)
                        (finish-output stream)
                        (with-output-to-string (out)
                          (loop for line = (read-line stream nil) while line do (write-line line out))))
                   (usocket:socket-close socket))))
             (crlf (&rest lines) (format nil "~{~A~C~C~}" (loop for l in lines append (list l #\Return #\Linefeed))))
             (http-get (path) (request (crlf (format nil "GET ~A HTTP/1.0" path) "")))
             (http-post (path body)
               (request (concatenate 'string
                                     (crlf (format nil "POST ~A HTTP/1.0" path)
                                           "Content-Type: application/json"
                                           (format nil "Content-Length: ~D" (length body)) "")
                                     body)))
             (answers-p (response status text)
               (and (search status response :end2 (position #\Newline response)) (search text response) t)))
      (unwind-protect
           (progn
             (expect "server: / is the page" (answers-p (http-get "/") "200" "<html") t)
             (expect "server: the script is served as UTF-8"
                     (answers-p (http-get "/static/app.js") "200" "charset=utf-8") t)
             (expect "server: /api/worlds" (answers-p (http-get "/api/worlds") "200" "\"zf\"") t)
             (expect "server: an entry, in textbook notation"
                     (answers-p (http-get "/api/entry?world=zf&k=20") "200" "\"conclusion\"") t)
             (expect "server: a missing entry is a 400"
                     (answers-p (http-get "/api/entry?world=zf&k=99999") "400" "No entry") t)
             (expect "server: an unknown world is a 400"
                     (answers-p (http-get "/api/entries?world=nope") "400" "Unknown world") t)
             (expect "server: an unknown path is a 404" (answers-p (http-get "/nope") "404" "") t)
             (expect "server: a proof is checked"
                     (answers-p (http-post "/api/check" "{\"world\":\"zf\",\"proof\":\"((0 (.eq v0 v0) :axiom (iv.1)))\"}")
                                "200" "\"ok\":true")
                     t)
             (expect "server: a request that is not an object is a 400"
                     (answers-p (http-post "/api/check" "[1]") "400" "JSON object") t))
        (stop-web-server acceptor)))))

(defun run-web-self-tests ()
  (call-with-tally
   "web self-tests"
   (lambda ()
     (let* ((worlds (load-worlds)) (zf (find-world "zf" worlds)))
       (test-web-render zf)
       (test-web-api zf)
       (test-web-links zf)
       (test-web-deps zf)
       (test-web-safe-read zf)
       (test-web-static-export worlds)
       (test-web-server worlds)))))
