;;;; library.lisp -- loading library files, and the theories they make up

(in-package :ledger-kernel)

(defparameter *foundation-systems*
  '("hilbert-library/00-fol-language.system" "hilbert-library/00-classical-logic.system"
    "hilbert-library/00-equality.system" "hilbert-library/00-description.system"
    "hilbert-library/00-connectives.system")
  "Classical first-order logic with equality, descriptions and connectives.")

(defparameter *logic-modules*
  '("hilbert-library/01-propositional-core.ledger" "hilbert-library/02-predicate-core.ledger"
    "hilbert-library/03-equality-core.ledger")
  "The first theorems of every theory.")

(defparameter *theories*
  `(("zf" "ZF set theory"
     (,@*foundation-systems*
      "zf-library/00-zf.system"
      ,@*logic-modules*
      "hilbert-library/05-classical-logic.ledger" "hilbert-library/06-connectives.ledger"
      "hilbert-library/07-quantifier-schemas.ledger" "zf-library/01-empty-set.ledger"))
    ("peano" "Peano arithmetic"
     (,@*foundation-systems*
      "hilbert-library/00-peano-arithmetic.system" "hilbert-library/00-peano-order.system"
      ,@*logic-modules*
      "hilbert-library/04-peano-arithmetic.ledger"
      "hilbert-library/05-classical-logic.ledger" "hilbert-library/06-connectives.ledger"
      "hilbert-library/08-arithmetic.ledger" "hilbert-library/09-order.ledger"
      "hilbert-library/10-division.ledger")))
  "(ID TITLE FILES) of each theory, FILES under library/ in loading order.")

(defun theory-files (id)
  "The library files of the theory ID, in loading order."
  (or (third (assoc id *theories* :test #'string=))
      (error "Unknown theory ~S." id)))

(defun library-file (name)
  "The absolute pathname of NAME under library/."
  (asdf:system-relative-pathname :ledger-kernel (concatenate 'string "library/" name)))

(defun load-file (path &optional ledger)
  "LEDGER (or a new one) extended by the .system or .ledger file PATH."
  (if (string= (pathname-type path) "system")
      (bootstrap-kernel-from-spec-file path :ledger ledger)
      (read-ledger-from-file path :ledger ledger)))

(defun load-files (paths &optional ledger)
  "LEDGER (or a new one) extended by the files PATHS in order."
  (with-verdict-cache ()
    (reduce (lambda (ledger path) (load-file path ledger)) paths :initial-value ledger)))

(defun load-theory (id)
  "The ledger of the theory ID, e.g. \"zf\", every proof re-verified."
  (load-files (mapcar #'library-file (theory-files id))))
