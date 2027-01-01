;;;; export-static.lisp -- write the web UI as a static, read-only site
;;;;
;;;; From the repository root:
;;;;   sbcl --non-interactive --load tools/export-static.lisp          (-> site/)
;;;;   OUT=/path/to/dir sbcl --non-interactive --load tools/export-static.lisp
;;;;
;;;; Open site/index.html in a browser, or upload the folder to any static
;;;; host (GitHub Pages, Netlify, ...). Every proof is re-verified while the
;;;; worlds are loaded, so the export contains only what the kernel accepted.
;;;; Needs yason and Hunchentoot, as the web UI does.

(require :asdf)
#+quicklisp (ql:quickload '(:hunchentoot :yason) :silent t)
(asdf:load-asd (merge-pathnames "ledger-kernel.asd"))
(asdf:load-system :ledger-kernel/web)

(format t "~&Static site written to ~A~%"
        (ledger-kernel:export-static-site
         (or (uiop:getenvp "OUT") (merge-pathnames "site/" (uiop:getcwd)))))
