;;;; static-export.lisp -- write the web UI as a static site
;;;;
;;;; EXPORT-STATIC-SITE writes the same pages the server shows, with every
;;;; answer the server would give precomputed, so the site can be hosted
;;;; anywhere (GitHub Pages, any file server) or opened from disk:
;;;;
;;;;   DIR/index.html        the UI (web/static/index.html, relative paths)
;;;;   DIR/app.js, style.css  copied from web/static/
;;;;   DIR/data/worlds.js    window.LEDGER_STATIC: the worlds, when and from what
;;;;   DIR/data/ID.js        one world's entry list and every entry's detail
;;;;
;;;; The data is written as JavaScript, not JSON, so it loads with <script>
;;;; tags and works from file:// too. The static site is read-only: checking
;;;; a proof typed in the editor needs the kernel, i.e. the server.
;;;;
;;;; Every proof is re-verified when the worlds are loaded, so an export
;;;; only ever contains what the kernel accepted at that moment.

(in-package :ledger-kernel)

(defun write-text-file (path writer)
  "Create PATH with what the function WRITER writes to the stream it is given."
  (ensure-directories-exist path)
  (with-open-file (out path :direction :output :if-exists :supersede
                            :external-format :utf-8)
    (funcall writer out))
  path)

(defun read-web-file (name)
  (uiop:read-file-string (web-file name) :external-format :utf-8))

(defun write-world-data (world out)
  "Write everything the UI asks about WORLD as JavaScript: the entry list and
each entry. It is large, so it goes out entry by entry."
  (format out "window.LEDGER_STATIC.data[~A] = {\"entries\": " (encode-json-string (world-id world)))
  (yason:encode (api-entries world) out)
  (write-string ", \"entry\": {" out)
  (loop for e in (ledger-entries (world-ledger world))
        for separator = "" then ","
        do (format out "~A~%\"~D\": " separator (entry-k e))
           (yason:encode (api-entry world (entry-k e)) out))
  (format out "}};~%"))

(defun replace-once (html old new)
  "HTML with the first occurrence of OLD replaced by NEW."
  (let ((pos (or (search old html) (error "~S not found in index.html." old))))
    (concatenate 'string (subseq html 0 pos) new (subseq html (+ pos (length old))))))

(defun static-index-html ()
  "web/static/index.html, rewritten for a site served from its own folder:
relative asset paths, and the data loaded before the app."
  (replace-once
   (replace-once (read-web-file "index.html") "href=\"/static/style.css\"" "href=\"style.css\"")
   "<script src=\"/static/app.js\"></script>"
   (format nil "<script src=\"data/worlds.js\"></script>~%<script src=\"app.js\"></script>")))

(defun iso-timestamp ()
  (multiple-value-bind (s mi h d mo y) (decode-universal-time (get-universal-time) 0)
    (format nil "~4,'0D-~2,'0D-~2,'0DT~2,'0D:~2,'0D:~2,'0DZ" y mo d h mi s)))

(defun git-revision ()
  "Short commit hash of the checkout, or NIL (not a git checkout, no git)."
  (ignore-errors
   (let ((out (uiop:run-program '("git" "rev-parse" "--short" "HEAD")
                                :directory (asdf:system-source-directory :ledger-kernel)
                                :output '(:string :stripped t) :ignore-error-status t)))
     (and (plusp (length out)) (every #'alphanumericp out) out))))

(defun static-site-files (worlds)
  "The site as a list of (RELATIVE-PATH . WRITER), for WRITE-TEXT-FILE."
  (flet ((text (string) (lambda (out) (write-string string out))))
    (list* (cons "index.html" (text (static-index-html)))
           (cons "app.js" (text (read-web-file "app.js")))
           (cons "style.css" (text (read-web-file "style.css")))
           (cons "data/worlds.js"
                 (text (format nil "window.LEDGER_STATIC = ~A;~%"
                               (encode-json-string (json-obj "worlds" (api-worlds worlds)
                                                             "generated" (iso-timestamp)
                                                             "revision" (git-revision)
                                                             "data" (json-obj))))))
           (loop for w in worlds
                 collect (let ((w w))
                           (cons (format nil "data/~A.js" (world-id w))
                                 (lambda (out) (write-world-data w out))))))))

(defun export-static-site (directory &optional (worlds (load-worlds)))
  "Write the static site into DIRECTORY (created if needed; existing files
of the same names are replaced). Returns DIRECTORY."
  (let ((dir (uiop:ensure-directory-pathname directory)))
    (loop for (path . writer) in (static-site-files worlds)
          do (write-text-file (merge-pathnames path dir) writer))
    dir))
