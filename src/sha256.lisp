;;;; sha256.lisp -- SHA-256 (FIPS 180-4) of a string

(in-package :ledger-kernel)

(defun first-primes (n)
  (loop for k from 2
        when (loop for d from 2 to (isqrt k) never (zerop (mod k d))) collect k into primes
        when (= (length primes) n) return primes))

(defun integer-root (n degree)
  "The integer part of the DEGREE-th root of N."
  (let ((low 0) (high (ash 1 (ceiling (integer-length n) degree))))
    (loop while (< (1+ low) (1+ high))
          do (let ((middle (ceiling (+ low high) 2)))
               (if (<= (expt middle degree) n) (setf low middle) (setf high (1- middle)))))
    low))

(defun root-fractions (n degree)
  "The first 32 bits of the fractional parts of the DEGREE-th roots of the
first N primes: how the standard defines its constants."
  (map 'vector (lambda (p) (ldb (byte 32 0) (integer-root (ash p (* 32 degree)) degree)))
       (first-primes n)))

(defparameter *sha256-start* (root-fractions 8 2))
(defparameter *sha256-rounds* (root-fractions 64 3))

(defun utf-8-octets (string)
  "The UTF-8 encoding of STRING, as a list of octets."
  (loop for ch across string
        for code = (char-code ch)
        append (flet ((tail (n) (loop for i from (1- n) downto 0
                                      collect (logior #x80 (ldb (byte 6 (* 6 i)) code)))))
                 (cond ((< code #x80) (list code))
                       ((< code #x800) (cons (logior #xC0 (ash code -6)) (tail 1)))
                       ((< code #x10000) (cons (logior #xE0 (ash code -12)) (tail 2)))
                       (t (cons (logior #xF0 (ash code -18)) (tail 3)))))))

(defun sha256 (string)
  "The SHA-256 of the UTF-8 encoding of STRING, in hexadecimal."
  (let* ((octets (utf-8-octets string))
         (bits (* 8 (length octets)))
         (padding (mod (- 55 (length octets)) 64))
         (message (coerce (append octets '(#x80) (make-list padding :initial-element 0)
                                  (loop for i from 7 downto 0 collect (ldb (byte 8 (* 8 i)) bits)))
                          'vector)))
    (format nil "~(~{~8,'0X~}~)"
            (coerce (loop with hash = *sha256-start*
                          for start from 0 below (length message) by 64
                          do (setf hash (sha256-block hash message start))
                          finally (return hash))
                    'list))))

(defun sha256-block (hash message start)
  "HASH after the 64 octets of MESSAGE from START."
  (let ((w (make-array 64)))
    (flet ((add (&rest xs) (ldb (byte 32 0) (reduce #'+ xs)))
           (rotate (x n) (logior (ash x (- n)) (ldb (byte 32 0) (ash x (- 32 n))))))
      (dotimes (i 64)
        (setf (aref w i)
              (if (< i 16)
                  (loop with word = 0 for j below 4
                        do (setf word (logior (ash word 8) (aref message (+ start (* 4 i) j))))
                        finally (return word))
                  (let ((x (aref w (- i 15))) (y (aref w (- i 2))))
                    (add (aref w (- i 16)) (aref w (- i 7))
                         (logxor (rotate x 7) (rotate x 18) (ash x -3))
                         (logxor (rotate y 17) (rotate y 19) (ash y -10)))))))
      (destructuring-bind (a b c d e f g h) (coerce hash 'list)
        (dotimes (i 64)
          (let ((t1 (add h (logxor (rotate e 6) (rotate e 11) (rotate e 25))
                         (logxor (logand e f) (logandc1 e g))
                         (aref *sha256-rounds* i) (aref w i)))
                (t2 (add (logxor (rotate a 2) (rotate a 13) (rotate a 22))
                         (logxor (logand a b) (logand a c) (logand b c)))))
            (setf h g g f f e e (add d t1) d c c b b a a (add t1 t2))))
        (map 'vector #'add hash (list a b c d e f g h))))))
