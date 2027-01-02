;;;; worlds.lisp -- the ledgers the web UI shows
;;;;
;;;; A WORLD is the ledger of one theory (library.lisp) together with what
;;;; the UI needs to look up in it. It is built once by LOAD-WORLD and only
;;;; read afterwards, so request threads can share it.

(in-package :ledger-kernel)

(defstruct world
  (id nil :read-only t) (title nil :read-only t) (ledger nil :read-only t)
  (modules nil :read-only t)   ; list of (FILE FIRST-K LAST-K), in load order
  (sources nil :read-only t)   ; hash table, theorem name -> the text it was made from
  (symbols nil :read-only t)   ; hash table, symbol -> K of its entry
  (deps nil :read-only t))     ; the citation graph (deps.lisp)

(defun load-world (id)
  "The world of the library's theory ID; every proof is re-verified."
  (let ((files (theory-all-files id)) (ledger nil) (modules nil))
    (with-verdict-cache ()
      (dolist (file files)
        (let ((before (if ledger (ledger-count ledger) 0)))
          (setf ledger (load-file file ledger))
          (push (list (module-label file) (1+ before) (ledger-count ledger)) modules))))
    (make-world :id id :title (theory-title (read-theory id)) :ledger ledger :modules (nreverse modules)
                :sources (theorem-sources files)
                :symbols (symbol-index ledger) :deps (build-deps ledger))))

(defun module-label (file)
  "FILE's directory and name, e.g. zf/00-zf.system."
  (format nil "~A/~A" (first (last (pathname-directory file))) (file-namestring file)))

(defun theorem-sources (files)
  "Hash table from the name of each theorem proved from a hypothesis that was
then discharged, (:th-ded ...) in the .proof files of FILES, to that text. It
is shorter than the proof made from it. Only shown; nothing checks it."
  (let ((table (make-hash-table :test #'eq)))
    (dolist (file files table)
      (let ((source (probe-file (make-pathname :type "proof" :defaults file))))
        (dolist (command (and source (read-forms-from-file source)))
          (when (eq (first command) :th-ded)
            (destructuring-bind (name hypothesis proof) (rest command)
              (setf (gethash name table)
                    (format nil "(:th-ded ~A~% ~A~% (~{~A~^~%  ~}))" (render-sexp name)
                            (render-sexp hypothesis) (mapcar #'render-sexp proof))))))))))

(defun load-worlds ()
  "The worlds of all the library's theories."
  (mapcar #'load-world (theory-ids)))

(defun find-world (id worlds)
  (or (find id worlds :key #'world-id :test #'string=)
      (error "Unknown world ~S." id)))

(defun introduced-symbol (e)
  "The symbol that vocabulary entry E introduces, or NIL."
  (let* ((payload (entry-payload e))
         (sym (case (entry-kind e)
                ((atomic-wff-symbol variable-symbol) payload)
                (predicate-schema-symbol (first payload))
                (abbreviation (car (first payload)))
                ;; e.g. (wff? (.to ?A ?B)) or (term? zero)
                ((wff? term? var?)
                 (let ((form (second (third payload)))) (if (consp form) (car form) form))))))
    (and (symbolp sym) (not (pat-var-p sym)) sym)))

(defun symbol-index (ledger)
  "Hash table from each symbol of the language to the number of the first
entry that introduced it."
  (let ((index (make-hash-table :test #'eq)))
    (dolist (e (reverse (ledger-entries ledger)) index)
      (let ((sym (introduced-symbol e)))
        (when sym (setf (gethash sym index) (entry-k e)))))))

(defun symbol-entry-number (sym world)
  (values (gethash sym (world-symbols world))))

(defun entry-module (world k)
  "The library file that admitted entry K."
  (first (find-if (lambda (m) (<= (second m) k (third m))) (world-modules world))))
