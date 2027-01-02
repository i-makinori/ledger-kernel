;;;; reading.lisp -- reading .system and .ledger files as data

(in-package :ledger-kernel)

;;; A file is a list of S-expressions made of parentheses, names, keywords,
;;; non-negative integers and comments; the hash of a record (foundations.lisp)
;;; is the only string. Nothing else of Lisp's syntax is accepted.
;;;
;;; The kernel only asks whether two symbols are the same one, so it does not
;;; care how a name is spelled. People do, and the rule is enforced here, where
;;; text becomes symbols (and in web/safe-read.lisp, for the editor). A name
;;; consists of
;;;   0-9 a-z A-Z _ - . + * /
;;; and is not a number. Upper and lower case are the same. Three first
;;; characters are the kernel's: ? for pattern variables (?A), @ for
;;; meta-forms (@subst), % for its fresh variables (%0). A last ? is accepted
;;; (wff_to?).
;;;
;;; A name has no parts: x_1 is not x at 1, and no substitution changes it.
;;; What depends on i is written (x i).

(defun written-name-p (name)
  "T iff the string NAME, in upper case, is spelled as a name (see above)."
  (let* ((end (length name))
         (first (and (plusp end) (char name 0)))
         (start (if (find first "?@%") 1 0))
         (end (if (and (> end 1) (char= (char name (1- end)) #\?)) (1- end) end)))
    (and (< start end)
         (loop for i from start below end
               always (find (char name i) (if (eql first #\%)
                                              "0123456789"
                                              "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_-.+*/")))
         t)))

(defun written-atom-p (x record-p)
  "T iff the atom X may stand in a file; RECORD-P says it is in a record. A
symbol of another package (written cl-user::v0) would look like V0 later."
  (typecase x
    (null t)
    (keyword t)
    (symbol (and (eq x (find-symbol (symbol-name x) :ledger-kernel)) (written-name-p (symbol-name x))))
    (string record-p)
    (t (typep x '(integer 0)))))

(defparameter *max-form-depth* 2000
  "Deepest car/cdr nesting accepted in a formula read from a file. The
kernel walks formulas recursively, so deeper data could exhaust the stack.
The libraries stay below 100. The number of lines of a proof has no limit.")

(defun command-proof (form)
  "The list of proof lines in the command FORM, or NIL."
  (and (consp form) (member (car form) '(:th :th-ded)) ; :TH-DED in a .proof file
       (proper-list-p form)
       (car (last form))))

(defun check-plain-tree (form path)
  "Signal an error unless FORM is a finite tree of WRITTEN-ATOM-Ps: no cons
reachable twice (the reader shares conses only for #n= / #n#, which also
make cycles)
and no nesting deeper than *MAX-FORM-DEPTH*, not counting the way along the
lines of a proof. Iterative, so a hostile form cannot exhaust the stack
here; linear in FORM's size."
  (let ((seen (make-hash-table :test #'eq))
        (proof (command-proof form))
        (record-p (and (consp form) (eq (car form) :rests-on)))
        (stack (list (list form 0 nil))))
    (loop while stack
          do (destructuring-bind (x depth lines-p) (pop stack)
               (when (and (atom x) (not (written-atom-p x record-p)))
                 (error "READ-FORMS-FROM-FILE: ~A contains ~S, which is not a name or a ~
                         non-negative integer. Names consist of 0-9 a-z _ - . + * /" path x))
               (when (consp x)
                 (when (gethash x seen)
                   (error "READ-FORMS-FROM-FILE: ~A contains shared or circular ~
                           structure (#n= / #n#), which is not allowed." path))
                 (when (> depth *max-form-depth*)
                   (error "READ-FORMS-FROM-FILE: ~A nests deeper than ~D." path *max-form-depth*))
                 (setf (gethash x seen) t)
                 (let ((lines-p (or lines-p (eq x proof))))
                   (push (list (car x) (1+ depth) nil) stack)
                   (push (list (cdr x) (if lines-p depth (1+ depth)) lines-p) stack)))))
    form))

(defun check-plain-text (path)
  "Signal an error unless the text of PATH can be read without surprises:
parentheses at most *MAX-FORM-DEPTH* deep, and none of the reader's own
notations (' ` , | \\ #...) but #| comments |#. The
reader recurses on all of these, and its stack overflow cannot always be
caught, so this looks at the characters before anything is read."
  (with-open-file (in path :direction :input)
    (let ((depth 0) (start-p t))        ; START-P: a token may start here
      (labels ((next () (read-char in nil))
               (fail (fmt &rest args) (error "READ-FORMS-FROM-FILE: ~A ~?" path fmt args))
               (skip-block-comment ()
                 (loop with level = 1
                       while (plusp level)
                       do (let ((c (next)) (after (peek-char nil in nil)))
                            (cond ((null c) (return))
                                  ((and (eql c #\|) (eql after #\#)) (next) (decf level))
                                  ((and (eql c #\#) (eql after #\|)) (next) (incf level)))))))
        (loop for c = (next) while c
              do (case c
                   (#\( (when (> (incf depth) *max-form-depth*)
                          (fail "nests deeper than ~D." *max-form-depth*)))
                   (#\) (decf depth))
                   (#\; (loop for c = (next) until (or (null c) (char= c #\Newline))))
                   (#\" (loop for c = (next) until (or (null c) (char= c #\"))
                             when (char= c #\\) do (fail "uses \\, which is not allowed.")))
                   ((#\' #\` #\, #\| #\\) (fail "uses the character ~A, which is not allowed." c))
                   (#\# (unless (and start-p (eql (peek-char nil in nil) #\|))
                          (fail "uses # notation, which is not allowed."))
                    (next)
                    (skip-block-comment)
                    (setf c #\Space)))
                 (setf start-p (find c '(#\( #\) #\" #\; #\Space #\Tab #\Newline #\Return #\Page))))))))

(defun read-forms-from-file (path)
  "Every top-level form in PATH, read as data only: standard readtable,
*READ-EVAL* NIL (so #. cannot run code), symbols in LEDGER-KERNEL, and
each form a plain finite tree (CHECK-PLAIN-TEXT, CHECK-PLAIN-TREE). A
hostile .ledger or .system file can fail to load but cannot execute or
hang the checker."
  (check-plain-text path)
  (with-open-file (in path :direction :input)
    (with-standard-io-syntax
      (let ((*read-eval* nil)
            (*package* (find-package :ledger-kernel)))
        (handler-case
            (loop for form = (read in nil in)   ; the stream itself as EOF marker
                  until (eq form in)
                  collect (check-plain-tree form path))
          ;; The reader itself recurses on nesting; turn a stack overflow
          ;; into an ordinary error instead of killing the process.
          (storage-condition ()
            (error "READ-FORMS-FROM-FILE: ~A nests too deeply to read." path)))))))
