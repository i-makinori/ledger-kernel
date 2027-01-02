# Ledger Kernel

[日本語](README_JP.md)

A Hilbert-style proof checker in Common Lisp (a prototype). It checks a proof line by line: does each line
follow from the axioms, the inference rules and the theorems already there?

- **An append-only ledger**: symbols, rules, axioms and theorems are numbered entries, and a proof can cite only
  earlier ones. A ledger is an immutable value; admitting something returns a new ledger.
- **Re-verified at every citation**: citing a theorem instantiates its stored proof and checks it from scratch.
- **Systems are data**: the logic itself is written in `.system` files. Propositional logic, first-order logic,
  Peano arithmetic and ZF are all defined this way.
- **Everything else is an abbreviation**: ∧, ∃, ≤ and defined functions are expanded into primitive symbols before
  checking. They add no axioms.
- **Bound variables have no names**: the kernel uses de Bruijn indices, so alpha-equivalent formulas are equal.

How it works is explained in [docs/guide.md](docs/guide.md) (Japanese).

## Using it

SBCL is all you need. Start `sbcl` at the root of the repository.

```lisp
(require :asdf)
(asdf:load-asd (merge-pathnames "ledger-kernel.asd"))
(asdf:load-system :ledger-kernel)
(in-package :ledger-kernel)

(defparameter *L* (load-theory "zf"))       ; or "peano"; re-verifies every proof

;; From A and B, A
(check-k-proof '((0 (.and a b) :hyp nil)
                 (1 (.to (.and a b) a) :th (th-and-elim-l))
                 (2 a :ir (mp 1 0)))
               *L*)
;=> T        or NIL and the number of the first rejected line

;; A new ledger with one more theorem
(defparameter *L2*
  (check-and-extend *L* 'th 'th-eq-self '((0 (.eq v0 v0) :axiom (iv.1)))))
```

| Function | What it does |
|---|---|
| `load-theory`, `load-files` | load the library, or your own `.system` and `.ledger` files |
| `check-k-proof` | check a proof |
| `check-and-extend` | admit a proof as a theorem |
| `check-and-extend-by-deduction-direct` | expand a proof of Γ, H ⊢ Φ into one of Γ ⊢ H → Φ and admit it |
| `define-function-by-description` | define a function from existence and uniqueness theorems |
| `write-ledger-to-file` | save a ledger as a `.ledger` file |
| `foundations` | the axioms and inference rules a theorem rests on |

### Web UI

It needs Hunchentoot and yason (`apt install cl-hunchentoot cl-yason`).

```bash
sbcl --load tools/serve.lisp                              # http://127.0.0.1:8080/
sbcl --non-interactive --load tools/export-static.lisp    # write a read-only static site to site/
```

To serve it publicly, see [web/deploy/](web/deploy/README.md).

### Tests and profiling

```bash
sbcl --non-interactive --eval '(require :asdf)' \
     --eval '(asdf:load-asd (merge-pathnames "ledger-kernel.asd"))' \
     --eval '(asdf:test-system :ledger-kernel)'      # :ledger-kernel/web for the web UI
sbcl --script tools/profile.lisp                     # time and memory per file, and the slow functions
```

There are 496 kernel tests and 62 web tests. Many are "attacks": wrong proofs that must be rejected.

## Writing a proof

A proof is a list of lines `(NUMBER FORMULA ROLE BY)`.

| Role | By | Meaning |
|---|---|---|
| `:hyp` | `nil` | a hypothesis |
| `:axiom` | `(iii.1 t)` | an axiom and its extra arguments |
| `:ir` | `(mp 1 0)`, `(gen 3 v0)` | an inference rule, the lines it uses, extra arguments |
| `:th` | `(th-foo 1 2 :inst (...))` | a theorem, the lines for its premises, a substitution (rarely needed) |

| S-expression | Meaning | S-expression | Meaning |
|---|---|---|---|
| `(.to a b)` | A → B | `(.forall x a)` | ∀x A |
| `(.neg a)` | ¬A | `(.exists x a)` | ∃x A |
| `(.and a b)`, `(.or a b)` | A ∧ B, A ∨ B | `(.exists1 x a)` | ∃!x A |
| `(.iff a b)` | A ↔ B | `(.iota x a)` | the one x such that A |
| `(.eq s t)`, `(.in s t)` | s = t, s ∈ t | `(p t)` | predicate schema P(t) |
| `zero`, `(s t)`, `(+ s t)`, `(* s t)` | 0, S(t), s+t, s·t | `(empty)` | ∅ |

`a` to `h` stand for any formula; `v0`, `v1`, … are variables.

## Library

| Where | What |
|---|---|
| `library/hilbert-library/00-*.system` | language, classical logic, equality, descriptions, connectives, Peano arithmetic, order |
| `01`–`03`, `05`–`07` | lemmas on propositions, predicates, equality, connectives, quantifiers |
| `04`, `08`–`10` | laws of + and ·, order, division, Gödel's β function |
| `library/zf-library/` | the ZF axioms (without Choice) and the empty set |

The loading order is `*theories*` in `src/library.lisp`.

## What is trusted

**Checked**
- Every theorem, when it is admitted and each time it is cited: the whole instantiated proof, and that its
  hypotheses and conclusion match the citation. A bug in finding the substitution cannot let a wrong citation pass.
- `.ledger` files. They are read as data only and every proof is re-verified, so a damaged file can only fail to
  load. Redeclaring a constant of the language such as `zero` as a variable, or writing the kernel's internal
  notation, is refused.
- What it was proved from. A `.ledger` file can begin with a list of the axioms, rules, etc. that it rests on and the
  SHA-256 of their contents. Loading compares them, and refuses the file on a different system. Every library file
  has one.
- Proofs made by tools, and function definitions.
- The Deduction Theorem. A `th-ded` is an abbreviation: it is expanded into a proof that does not use the theorem,
  and that proof is checked. If it cannot be expanded, it is not admitted.

**Trusted**
- The kernel's code (`src/`).
- The axioms, rules and formation rules of `.system` files. An inconsistency cannot be seen from inside.

Nothing protects a ledger from code in the same Lisp image; when in doubt, reload it from its files. There is no
second, independent checker yet.

## Layout

```
src/        the kernel and the loading tools (src/package.lisp says what each file is for)
web/        the web UI; outside the kernel, it only reads ledgers
library/    systems and theorems
tests/      kernel tests
tools/      server, static export, profiling, records, generator of the arithmetic library
backup/     removed features (never loaded)
```

## Next

- Checking the kernel by hand, and a second checker written independently
- More of ZF: pairs, unions, ordered pairs, natural numbers
- Less laborious ways to write proofs (raw Hilbert proofs get long)
- Updating `tools/generate-arithmetic-ledger.lisp`, which has not worked since ∃ became an abbreviation (the
  generated `08`–`10` are valid)

After changing the library or a system, rewrite the records with `sbcl --script tools/seal-library.lisp` and look at
the difference.

MIT license.
