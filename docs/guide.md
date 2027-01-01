# Ledger Kernel ガイド

仕組みの説明です。使い方は [README](../README_JP.md) を見てください。

1. [台帳と検証](#1-台帳と検証)
2. [体系を定義する: `.system`](#2-体系を定義する-system)
3. [演繹定理](#3-演繹定理)
4. [略記と関数の定義](#4-略記と関数の定義)
5. [存在と確定記述](#5-存在と確定記述)
6. [定理の引用と代入](#6-定理の引用と代入)
7. [束縛変数](#7-束縛変数)
8. [記憶化](#8-記憶化)
9. [Web UI](#9-web-ui)
10. [ソースの構成](#10-ソースの構成)

## 1. 台帳と検証

台帳は、番号 k の付いたエントリの列です。

| 種類 | 中身 |
|---|---|
| `atomic-wff-symbol`, `variable-symbol`, `predicate-schema-symbol` | 記号の宣言 |
| `term?`, `wff?` | 形成規則（何が項・論理式か） |
| `axiom`, `irule` | 公理と推論規則 |
| `abbreviation` | 略記 |
| `th`, `th-ded` | 定理と、演繹定理で仮定を1つ離脱した定理 |
| `meta-predicate`, `meta-constructor`, `deduction-discharge`, `deduction-case` | 体系が宣言するメタ形式と演繹定理 |

`check-k-proof` は証明を1行ずつ確かめます。定理を引用した行では、その定理の証明に代入を施し、**その定理より前の
エントリだけ**を使って検証し直します。だから循環は起きません。記号と形成規則だけは後から足したものも見えるので、
論理の補題を、後で定義した ∅ などにも使えます。形成規則は何も証明しないので、健全性には影響しません。

`.ledger` ファイルは、台帳を組み立てるコマンドの列です。読み込むと、すべて検証し直します。

```lisp
(:declare-variable-symbol x4)
(:declare-predicate-schema-symbol p 1)
(:th 名前 証明)
(:th-ded 名前 離脱する仮定 証明)
(:define-function-by-description 名前 引数 出力変数 もう1つの変数 論理式 存在定理 一意性定理)
```

## 2. 体系を定義する: `.system`

論理そのものを、データとして書きます。

```lisp
;; → だけの論理
(:wff-formation wff_to? ((wff? ?A) (wff? ?B)) (wff? (.to ?A ?B)))
(:irule MP ((wff? ?A) (wff? ?B)) (((.to ?A ?B) ?A) nil :=> ?B))
(:axiom K  ((wff? ?A) (wff? ?B)) (nil (.to ?A (.to ?B ?A))))
```

| 宣言 | 形 |
|---|---|
| `:term-formation`, `:wff-formation` | 名前 条件 `(term? パターン)` |
| `:axiom` | 名前 条件 `(追加引数 結論)` |
| `:irule` | 名前 条件 `(前提 追加引数 :=> 結論)` |
| `:abbreviation` | `(頭部 ?引数...)` 本体 |
| `:atomic-wff-symbols`, `:variable-symbols` | 記号... |
| `:meta-predicate`, `:meta-constructor` | `@名前 ?引数...` |
| `:meta-theorem` | `deduction` 節...（3節） |

`?A` はパターン変数です。条件には `(wff? ?A)` などの型と、`@` の付く側条件を書きます。`@` の付くものはカーネルの
カタログから選び、使う前に宣言します。

| メタ形式 | 意味 |
|---|---|
| `(@not-free-in? ?x ?A)` | x は A に自由に現れない |
| `(@not-free-in-dependencies? ?x)` | x は、開いている仮定のどれにも自由に現れない（Gen の条件） |
| `(@subst-ok? ?x ?t ?A)` | t を A の x に代入できる |
| `(@substitutes? ?x ?t ?A ?B)` | B は A[t/x] である |
| `(@subst ?x ?t ?A)` | A[t/x]（パターンの中で計算する） |

標準の体系は、言語 → 論理 → 等号 → 確定記述 → 理論の順に重ねます。論理だけを替えたいときは
`00-classical-logic.system` を差し替えます。

**`.system` は信頼されます。** 条件を書き忘れると、黙って健全でない体系になります。公理を足すときは、
`tests/type-condition-tests.lisp` の表に1行足してください。条件が抜けていれば、テストが失敗します。

1つの記号の役割は1つです。形成規則に現れる定数（`zero` など）は、変数や命題記号として宣言できません。できてしまうと、
P1 から ∀zero (S x ≠ zero)、さらに S x ≠ S x が出ます。

## 3. 演繹定理

「Γ, H ⊢ Φ なら Γ ⊢ H → Φ」は体系の規則しだいなので、体系が宣言します。推論規則ごとに1つの場合（`:case`）を書きます。

```lisp
(:meta-theorem deduction
  (:discharge (@vdash ?H ?A) (.to ?H ?A))
  (:case MP ((wff? ?H) (wff? ?A) (wff? ?B))
         (((@vdash ?H (.to ?A ?B)) (@vdash ?H ?A)) nil :=> (@vdash ?H ?B))
         (:proof ((1 (.to (.to ?H (.to ?A ?B)) (.to (.to ?H ?A) (.to ?H ?B))) :axiom (II.2))
                  (2 (.to (.to ?H ?A) (.to ?H ?B)) :ir (MP 1 :premise-0))
                  (3 (.to ?H ?B) :ir (MP 2 :premise-1)))))
  ...)
```

- `(@vdash ?H ?A)` は「H に依存する行 A が、Γ ⊢ H → A になる」という意味です。
- `:assumption` は H 自身、`:independent` は H に依存しない行の場合です。
- `:proof` は型紙です。`:premise-i` は H → (i 番目の前提)、`:line` は元の行を指します。

`th-ded` を登録するとき、すべての行がどれかの場合に当てはまることを確かめます。型紙がそろっていれば、証明を
Γ ⊢ H → Φ の**普通の証明に展開**して検証するので、演繹定理を信頼しません。型紙がない場合（今は IOTA だけ）は宣言を信頼し、
そのことをエントリに残します。展開した証明は `expand-deduction-entry` で取り出せます。

## 4. 略記と関数の定義

カーネルの結合子は `.to` と `.neg`、束縛子は `.forall` と `.iota` だけです。ほかは略記で、検証の前に展開します。

```lisp
(:abbreviation (.and ?A ?B) (.neg (.to ?A (.neg ?B))))
(:abbreviation (.exists ?x ?A) (.neg (.forall ?x (.neg ?A))))
(:abbreviation (.le ?s ?t) (.exists ?z (.eq (+ ?s ?z) ?t)))
```

- `(.and a b)` と `(.neg (.to a (.neg b)))` は同じ式です。公理は要りません。
- 本体の束縛変数（`?z`）は、展開のたびに新しい変数になるので、引数を捕獲しません。
- 本体で使えるのは、それより前の略記だけです。
- 表示と保存には、書いたままの形を使います。

存在と一意性を証明してあれば、関数に名前を付けられます。

```lisp
(define-function-by-description *L* 'double '(v0) 'v1 'v2
  '(.eq v1 (+ v0 v0))                          ; double(v0) は、v1 = v0 + v0 となる v1
  'th-double-existence 'th-double-uniqueness)
```

`(double v0)` は `(.iota v1 (.eq v1 (+ v0 v0)))` の略記になり、定義式 `double-def` が定理として証明されます。

## 5. 存在と確定記述

∃ は ¬∀¬ の略記なので、導入と除去は定理です。

```lisp
;; P(t) → ∃x P(x)
(1 (.to (.eq v1 v1) (.exists v0 (.eq v0 v1)))
   :th (th-exists-intro :inst ((p (v0) (.eq v0 v1)) (v1 v1))))
;; ∃x P(x) と ∀w (P(w) → C) から C
(3 (.eq v1 v1) :th (th-exists-elim 0 2 :inst ((v1 v2))))
```

`(.iota x A)` は「A を満たすただ1つの x」という項です。推論規則 `IOTA` は、次の2行から A[(.iota x A)/x] を導きます。

- 存在: `(.exists x A)`
- 一意性: `(.forall y (.forall z (.to A[y/x] (.to A[z/x] (.eq y z)))))`

一意でないときの値は決めていません。`IOTA` が使えないだけです。

## 6. 定理の引用と代入

定理の中の `a`, `b`, … は任意の論理式、述語スキーマ `(p x)` は x に依存する任意の論理式を表します。代入する式は、ふつう
自動で見つかります。見つからないときや、変数を置き換えたいときは `:inst` で指定します。

| `:inst` の要素 | 意味 |
|---|---|
| `(a 論理式)` | 記号 a に論理式を代入する |
| `(p (x1 .. xn) 本体)` | p に λx1..xn. 本体 を代入する |
| `(v0 項)` | 定理の証明全体で、変数 v0 を項に置き換える |

原子記号 `a` は、周りの束縛変数を含む式にはなりません。依存するときは `(p x)` を使います。補題の中の変数と衝突して拒否された
ときは、`:inst ((v4 v3))` のように付け替えます。

引用が正しいかは、代入後の証明を検証し、仮定と結論が一致することだけで決まります。代入の探し方は信頼していません。

## 7. 束縛変数

カーネルの中では、束縛変数はインデックスです。`(:bv n)` は、間に n 個の束縛子を挟んだ外側の束縛子を指します。

| 書いた式 | カーネルの中 |
|---|---|
| `(.forall v0 (.forall v1 (.eq v0 v1)))` | `(.forall (.forall (.eq (:bv 1) (:bv 0))))` |
| `(.forall v3 (.forall v2 (.eq v3 v2)))` | 同上 |

- α同値な式は同じ値です。代入は記号の置き換えで済み、捕獲が起きません。
- 規則を当てはめるときは、束縛子を新しい変数 `%0`, `%1`, … で開きます。番号は入力だけから決まります。
- 画面では、束縛変数を `?bV₁`, `?bV₂`, … と表示します。

カーネル内部の記法を含む入力は拒否します。書いた式と、検証する式が食い違うからです。

| 拒否する入力 | 理由 |
|---|---|
| `(:bv n)` | 外側の束縛子に捕まる |
| `(.forall 本体)`（変数がない） | 中の変数が1つ内側にずれる |
| `@` の付く形 | 略記の中の `@subst` が、捕獲を避けずに計算される |

## 8. 記憶化

引用のたびに検証し直すと、入れ子の引用で手間が指数的に増えます。そこで、1回の検証や読み込みの間だけ、結果を覚えておきます。

- 覚えるのは、**側条件を1つも使わない定理**だけです。Gen や III.1 を通る証明は、必ず毎回検証します。「1つずつ確かめる」ことと
  「すべてについて言う」ことの境目（ω矛盾）を、覚えた結果で飛び越えないためです。
- 変わるのは速さだけで、判定は変わりません。`*memoize-citations*` を NIL にすると、記憶化しません。
- 別の検証やスレッドとは共有しません。`with-verdict-cache` で囲むと、その中の検証が1つのキャッシュを使います。

## 9. Web UI

ライブラリを閲覧し、証明を表と証明図で見て、書いた証明を検証できます。検証しても、台帳には何も足しません。

- 式の中の記号や規則名から、それを導入したエントリへ移れます。URL（`#zf/345`）は共有できます。
- 各エントリに、依存している公理・定義・推論規則と、それを使っている定理を表示します。

| | パス | 内容 |
|---|---|---|
| GET | `/api/worlds` | 理論の一覧 |
| GET | `/api/entries?world=zf` | エントリの一覧 |
| GET | `/api/entry?world=zf&k=345` | 1つのエントリと証明 |
| POST | `/api/check` | `{"world": "zf", "proof": "((0 ...) ...)"}` を検証する |

送られた証明は、Lisp の `read` を使わずに読みます。知らない記号は作らずに拒否します。長さ、検証時間、同時に走る検証の数にも
上限があります。

```lisp
(defparameter *server* (start-web-server :port 8080))   ; ledger-kernel/web を読み込んでから
(stop-web-server *server*)
```

## 10. ソースの構成

大域の状態は持ちません。関数は台帳を受け取り、新しい台帳を返します。例外は検証中のキャッシュ `*verdicts*` だけで、
1回の検証や読み込みの間だけ束縛されます。

| ファイル（`src/`） | 役割 |
|---|---|
| `tree`, `treap` | 木の走査と、永続的な索引 |
| `ledger`, `vocabulary` | 台帳と、その語彙 |
| `debruijn`, `abbreviation` | 束縛変数の変換と、略記の展開 |
| `meta`, `pattern`, `judgement` | 側条件、照合、形成規則と規則の適用 |
| `proof`, `schema`, `citation`, `memoization`, `k-proof` | 証明の形、代入、定理の引用、記憶化、行の検証 |
| `meta-theorem`, `admission`, `deduction` | 演繹定理の場合、定理の登録、`th-ded` の登録と展開 |
| `persistence`, `system-rules`, `system-spec` | 保存と読み込み、`.system` の検査と登録 |
| `function-definition`, `library` | 関数の定義、ライブラリの読み込み |

| ファイル（`web/`） | 役割 |
|---|---|
| `json`, `render`, `display` | JSON、教科書風の表示、エントリの見せ方 |
| `deps`, `worlds` | 引用関係、表示する理論 |
| `api`, `safe-read`, `check` | JSON API、安全な読み取り、エディタの検証 |
| `server`, `static-export` | HTTP サーバー、静的サイトの書き出し |
