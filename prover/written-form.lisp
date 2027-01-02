;;;; written-form.lisp -- writing kernel formulas the way people do

(in-package :ledger-kernel)

;;; The kernel stores formulas with abbreviations expanded and bound
;;; variables nameless. A generated proof is read by people too, so it is
;;; written with the abbreviations and variable names of the texts it was made
;;; from: each part of those texts that begins with an abbreviation is filed
;;; under its kernel form, and the formula is written with them. Which
;;; spelling is chosen changes nothing, as the kernel expands it again.

(defun note-written-parts (parts tree ledger)
  "The map PARTS, kernel form -> written form, with the parts of the written
TREE that begin with an abbreviation."
  (cond ((atom tree) parts)
        (t (let ((parts (if (and (symbolp (car tree)) (abbreviation-head-p (car tree) ledger))
                            (let ((form (named->db tree ledger)))
                              (if (tree-get parts form) parts (tree-put parts form tree)))
                            parts)))
             (reduce (lambda (parts x) (note-written-parts parts x ledger))
                     (if (proper-list-p tree) tree nil) :initial-value parts)))))

(defun written-form (form parts ledger)
  "The locally closed kernel FORM, written with PARTS."
  (labels ((write-form (x outer)
             (cond ((atom x) x)
                   ((tree-get parts x))
                   ((db-binder-p x)
                    (let ((v (pick (second x) outer)))
                      (list (first x) v (write-form (db-open (second x) v) (cons v outer)))))
                   (t (cons (write-form (car x) outer)
                            (loop for part in (cdr x) collect (write-form part outer))))))
           (pick (body outer)
             ;; A variable that is not used in BODY; if possible one with
             ;; which BODY is a known part.
             (let ((free (remove-if (lambda (v) (or (member v outer :test #'eq) (occurs-symbol-p v body)))
                                    (sigma-variable-symbols ledger))))
               (or (find-if (lambda (v) (tree-get parts (db-open body v))) free)
                   (first free)
                   (fresh-var (next-fresh-index body outer))))))
    (write-form form nil)))

(defun write-proof (proof parts ledger)
  "The kernel-form PROOF, written with PARTS."
  (flet ((write-part (x) (written-form x parts ledger)))
    (loop for (number formula role by) in proof
          collect (list number (write-part formula) role
                        (and (consp by) (cons (car by) (mapcar #'write-part (cdr by))))))))
