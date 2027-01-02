# Ledger Kernel

[English](README.md)

Common Lisp で書いた、Hilbert 流の証明検証系です（試作版）。証明を1行ずつ、公理・推論規則・既存の定理から
導けるか確かめます。

- **追記専用の台帳**: 記号・規則・公理・定理は、番号の付いたエントリです。証明が引用できるのは、自分より前の
  エントリだけです。台帳は不変の値で、登録すると新しい台帳が返ります。
- **引用のたびに再検証**: 定理を引用すると、保存してある証明に代入を施し、最初から検証し直します。
- **体系はデータ**: 論理そのものを `.system` ファイルに書きます。命題論理、一階述語論理、ペアノ算術、ZF 集合論は
  どれもこの仕組みで定義しています。
- **原始的なもの以外は略記**: ∧・∃・≤ や定義した関数は、原始的な記号に展開してから検証します。公理は増えません。
- **束縛変数に名前がない**: カーネルの中では de Bruijn インデックスなので、α同値な式は同じ値です。

仕組みの説明は [docs/guide.md](docs/guide.md) にあります。

## 使い方

SBCL だけで動きます。理論は別のリポジトリ [ledger-math-library](https://github.com/i-makinori/ledger-math-library) にあります。2つを並べて置き（または、場所を
`LEDGER_LIBRARY` に書き）、こちらのルートで `sbcl` を起動します。

```bash
git clone https://github.com/i-makinori/ledger-kernel
git clone https://github.com/i-makinori/ledger-math-library
cd ledger-kernel && sbcl
```

```lisp
(require :asdf)
(asdf:load-asd (merge-pathnames "ledger-kernel.asd"))
(asdf:load-system :ledger-kernel)
(in-package :ledger-kernel)

(defparameter *L* (load-theory "zf"))       ; または "peano"。全証明を検証し直す

;; A ∧ B から A
(check-k-proof '((0 (.and a b) :hyp nil)
                 (1 (.to (.and a b) a) :th (th-and-elim-l))
                 (2 a :ir (mp 1 0)))
               *L*)
;=> T        通らないときは NIL と、最初に拒否した行の番号

;; 定理として登録した、新しい台帳
(defparameter *L2*
  (check-and-extend *L* 'th 'th-eq-self '((0 (.eq v0 v0) :axiom (iv.1)))))
```

| 関数 | 働き |
|---|---|
| `load-theory`, `load-files` | ライブラリや、自分の `.system`・`.ledger` を読み込む |
| `check-k-proof` | 証明を検証する |
| `check-and-extend` | 証明を定理として登録する |
| `define-function-by-description` | 存在と一意性の定理から関数を定義する |
| `write-ledger-to-file` | 台帳を `.ledger` に保存する |
| `foundations` | 定理が依存している公理と推論規則を返す |

### Web UI

Hunchentoot と yason が必要です（`apt install cl-hunchentoot cl-yason`）。

```bash
sbcl --load tools/serve.lisp                              # http://127.0.0.1:8080/
sbcl --non-interactive --load tools/export-static.lisp    # 閲覧専用の静的サイトを site/ に書き出す
```

公開するときは [web/deploy/](web/deploy/README.md) を見てください。

### テストと計測

```bash
sbcl --non-interactive --eval '(require :asdf)' \
     --eval '(asdf:load-asd (merge-pathnames "ledger-kernel.asd"))' \
     --eval '(asdf:test-system :ledger-kernel)'      # Web は :ledger-kernel/web
sbcl --script tools/profile.lisp                     # ファイルごとの時間・メモリと、遅い関数
```

カーネルは 409 件で、単体で動きます。Web は 65 件で、ライブラリが要ります。誤った証明が拒否されることを確かめる「攻撃」のテストを多く含みます。

## 証明の書き方

証明は行 `(番号 論理式 役割 根拠)` のリストです。

| 役割 | 根拠 | 意味 |
|---|---|---|
| `:hyp` | `nil` | 仮定 |
| `:axiom` | `(iii.1 t)` | 公理と追加引数 |
| `:ir` | `(mp 1 0)`, `(gen 3 v0)` | 推論規則、引用する行、追加引数 |
| `:th` | `(th-foo 1 2 :inst (...))` | 定理、前提の行、代入の指定（ふつうは不要） |

| S 式 | 意味 | S 式 | 意味 |
|---|---|---|---|
| `(.to a b)` | A → B | `(.forall x a)` | ∀x A |
| `(.neg a)` | ¬A | `(.exists x a)` | ∃x A |
| `(.and a b)`, `(.or a b)` | A ∧ B, A ∨ B | `(.exists1 x a)` | ∃!x A |
| `(.iff a b)` | A ↔ B | `(.iota x a)` | A を満たすただ1つの x |
| `(.eq s t)`, `(.in s t)` | s = t, s ∈ t | `(p t)` | 述語スキーマ P(t) |
| `zero`, `(s t)`, `(+ s t)`, `(* s t)` | 0, S(t), s+t, s·t | `(empty)` | ∅ |

`a`〜`h` は任意の論理式の代わりの記号、`v0`, `v1`, … は変数です。

## 理論

カーネルは、論理を1つも持っていません。理論は [ledger-math-library](https://github.com/i-makinori/ledger-math-library) にあり、1つの理論が1つのディレクトリです。そこに、
何を仮定するか（`.system`：言語・公理・規則・定義）、何が証明できるか（`.ledger`）、その証明を作るものが、まとめて入っています。
理論を足すには、ディレクトリを足します。カーネルは変わりません。

## 何を信頼しているか

**検証している**
- すべての定理。登録時にも引用時にも、代入後の証明全体を検証し、仮定と結論が引用と一致することを確かめます。
  代入を探す処理が間違っていても、誤った引用は通りません。
- `.ledger` ファイル。データとしてだけ読み、全証明を検証し直します。壊れていても、読み込みに失敗するだけです。
  言語の定数（`zero` など）を変数として宣言し直すことや、カーネル内部の記法を書くことも拒否します。
- 何のもとで証明したか。`.ledger` の先頭には、依存している公理・規則などの一覧と、その内容の SHA-256 を書けます。読み込む
  ときに照合し、体系が違えば拒否します。ライブラリのファイルにはすべて付いています。
- プログラムが作った証明と、関数の定義。カーネルにタクティクはなく、演繹定理も知りません。外のプログラムがすべての行を書き出し、
  カーネルはそれを確かめます。

**信頼している**
- カーネルのコード（`src/`）。
- 使う理論と、その土台になる理論の `.system`。矛盾していても、内側からは分かりません。

同じ Lisp の中からの改変は防げません。疑わしいときは、ファイルから読み直してください。カーネルを独立に確かめる
別実装の検証器は、まだありません。

## 構成

```
src/        カーネルと読み込みの道具（各ファイルの役割は src/package.lisp）
web/        Web UI。カーネルの外側で、台帳を読むだけ
tests/      カーネルのテストと、それが使う体系の写し
tools/      起動、静的サイトの書き出し、計測
backup/     外した機能（読み込まれない）
```

## これから

課題と予定は [todo.md](todo.md) にあります。

ライセンスは MIT です。
