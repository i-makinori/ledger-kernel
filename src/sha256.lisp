;;;; sha256.lisp -- SHA-256 (FIPS 180-4) of a string

(in-package :ledger-kernel)

(deftype sha256-word () '(unsigned-byte 32))
(deftype sha256-words () '(simple-array (unsigned-byte 32) (*)))
(deftype octets () '(simple-array (unsigned-byte 8) (*)))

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
  (map 'sha256-words (lambda (p) (ldb (byte 32 0) (integer-root (ash p (* 32 degree)) degree)))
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
                          'octets)))
    (format nil "~(~{~8,'0X~}~)"
            (coerce (loop with hash = *sha256-start*
                          for start from 0 below (length message) by 64
                          do (setf hash (sha256-block hash message start))
                          finally (return hash))
                    'list))))

(defun sha256-block (hash message start)
  "HASH after the 64 octets of MESSAGE from START."
  (declare (optimize speed) (type sha256-words hash) (type octets message)
           (type (integer 0 #.(ash most-positive-fixnum -1)) start))
  (let ((w (make-array 64 :element-type 'sha256-word)) (rounds *sha256-rounds*))
    (declare (type sha256-words rounds))
    (macrolet ((add (x &rest xs)
                 (reduce (lambda (sum x) `(ldb (byte 32 0) (+ ,sum ,x))) xs :initial-value x)))
      (flet ((rotate (x n)
               (declare (type sha256-word x) (type (integer 1 31) n))
               (logior (ash x (- n)) (ldb (byte 32 0) (ash x (- 32 n))))))
        (declare (inline rotate))
        (dotimes (i 64)
          (setf (aref w i)
                (if (< i 16)
                    (let ((at (+ start (* 4 i))))
                      (logior (ash (aref message at) 24) (ash (aref message (+ at 1)) 16)
                              (ash (aref message (+ at 2)) 8) (aref message (+ at 3))))
                    (let ((x (aref w (- i 15))) (y (aref w (- i 2))))
                      (add (aref w (- i 16)) (aref w (- i 7))
                           (logxor (rotate x 7) (rotate x 18) (ash x -3))
                           (logxor (rotate y 17) (rotate y 19) (ash y -10)))))))
        (let ((a (aref hash 0)) (b (aref hash 1)) (c (aref hash 2)) (d (aref hash 3))
              (e (aref hash 4)) (f (aref hash 5)) (g (aref hash 6)) (h (aref hash 7)))
          (declare (type sha256-word a b c d e f g h))
          (dotimes (i 64)
            (let ((t1 (add h (logxor (rotate e 6) (rotate e 11) (rotate e 25))
                           (logxor (logand e f) (logandc1 e g))
                           (aref rounds i) (aref w i)))
                  (t2 (add (logxor (rotate a 2) (rotate a 13) (rotate a 22))
                           (logxor (logand a b) (logand a c) (logand b c)))))
              (setf h g g f f e e (add d t1) d c c b b a a (add t1 t2))))
          (map 'sha256-words (lambda (x y) (add x y)) hash (list a b c d e f g h)))))))
