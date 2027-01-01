;;;; json.lisp -- plain data that yason encodes as JSON

(in-package :ledger-kernel)

(defun json-obj (&rest kv)
  "A JSON object from alternating keys and values."
  (let ((h (make-hash-table :test #'equal)))
    (loop for (k v) on kv by #'cddr do (setf (gethash k h) v))
    h))

(defun json-merge (&rest objects)
  "A new object with the members of all OBJECTS."
  (apply #'json-obj
         (loop for object in objects
               append (loop for k being the hash-keys of object using (hash-value v)
                            append (list k v)))))

(defun json-arr (list) (coerce list 'vector))

(defun json-map (fn list) (map 'vector fn list))

(defun json-bool (x) (if x 'yason:true 'yason:false))

(defun encode-json-string (data)
  (with-output-to-string (out) (yason:encode data out)))
