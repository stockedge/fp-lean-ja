module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.DependentTypes.DB"

#doc (Manual) "使用事例：型付きクエリ" =>
%%%
tag := "typed-queries"
file := "Worked-Example___-Typed-Queries"
%%%

添字族はほかの言語に似せたAPIを構築する際に非常に有用です。無効なHTMLの生成を許可しないHTML構築のライブラリを記述したり、設定ファイル形式の特定のルールをエンコードしたり、複雑なビジネス制約をモデル化したりするのに使用できます。この節では、このテクニックがより強力なデータベースクエリ言語を構築するために使えることの簡単なデモンストレーションとして、添字族を使用したLeanにおける関係代数のサブセットのエンコードについて説明します。

このサブセットではテーブル間で同じフィールド名が無いことなどの要件を強制するために型システムを使用し、クエリから返される値の型にスキーマを反映させるために型レベルの計算を使用します。しかし、これは現実的なシステムではありません。データベースは連結リストの連結リストとして表現され、型システムはSQLのものよりずっと単純であり、関係代数の演算子はSQLの演算子と一致しません。しかし、有用な原理やテクニックを示すには十分な規模です。

# データのユニバース
%%%
tag := "typed-query-data-universe"
%%%

この関係代数では、カラムに保持できる基本データは {anchorName DBType}`Int` 、{anchorName DBType}`String` 、{anchorName DBType}`Bool` 型で {anchorName DBType}`DBType` というユニバースで記述されます：

```anchor DBType
inductive DBType where
  | int | string | bool

abbrev DBType.asType : DBType → Type
  | .int => Int
  | .string => String
  | .bool => Bool
```

Using {anchorName DBType}`DBType.asType` allows these codes to be used for types.
For example:
```anchor mountHoodEval
#eval ("Mount Hood" : DBType.string.asType)
```
```anchorInfo mountHoodEval
"Mount Hood"
```

3つのデータベースの型はどれで記述された値であっても同値性を比較することは可能です。しかし、このことをLeanに説明するには少し手間がかかります。{anchorName BEqDBType}`BEq` を直接使うだけでは失敗します：
```anchor dbEqNoSplit
def DBType.beq (t : DBType) (x y : t.asType) : Bool :=
  x == y
```
```anchorError dbEqNoSplit
failed to synthesize instance of type class
  BEq t.asType

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
入れ子になったペアのユニバースと同じように、型クラスの検索では {anchorName dbEqNoSplit}`t` の値の可能性を自動的にチェックすることができません。解決策は、パターンマッチを使って {anchorTerm dbEq}`x` と {anchorName dbEq}`y` の型を絞り込むことです：

```anchor dbEq
def DBType.beq (t : DBType) (x y : t.asType) : Bool :=
  match t with
  | .int => x == y
  | .string => x == y
  | .bool => x == y
```
In this version of the function, {anchorName dbEq}`x` and {anchorName dbEq}`y` have types {anchorName DBType}`Int`, {anchorName DBType}`String`, and {anchorName DBType}`Bool` in the three respective cases, and these types all have {anchorName BEqDBType}`BEq` instances.
The definition of {anchorName dbEq}`DBType.beq` can be used to define a {anchorName BEqDBType}`BEq` instance for the types that are coded for by {anchorName DBType}`DBType`:

```anchor BEqDBType
instance {t : DBType} : BEq t.asType where
  beq := t.beq
```
This is not the same as an instance for the codes:

```anchor BEqDBTypeCodes
instance : BEq DBType where
  beq
    | .int, .int => true
    | .string, .string => true
    | .bool, .bool => true
    | _, _ => false
```
前者のインスタンスはコードによって記述された型から引き出された値の比較をしている一方で、後者はコード自体の比較しています。

同じ手法で {anchorName ReprAsType}`Repr` インスタンスも書くことができます。{anchorName ReprAsType}`Repr` クラスのメソッドは値を表示する際に演算子の優先順位なども考慮にいれるよう設計されていることから {anchorName ReprAsType}`reprPrec` と呼ばれます。依存パターンマッチによって型を絞り込むことで、{anchorName DBType}`Int` ・{anchorName DBType}`String` ・{anchorName DBType}`Bool` の {anchorName ReprAsType}`Repr` インスタンスから {anchorName ReprAsType}`reprPrec` メソッドを利用することができます：

```anchor ReprAsType
instance {t : DBType} : Repr t.asType where
  reprPrec :=
    match t with
    | .int => reprPrec
    | .string => reprPrec
    | .bool => reprPrec
```

# スキーマとテーブル
%%%
tag := "schemas"
%%%

スキーマはデータベースの各カラムの名前と型を記述します：

```anchor Schema
structure Column where
  name : String
  contains : DBType

abbrev Schema := List Column
```
実は、スキーマはテーブルの行を記述するユニバースと見なすことができます。空のスキーマはユニットタイプを、1つのカラムを持つスキーマはその値単独を、少なくとも2つのカラムを持つスキーマはタプルで表現されます：

```anchor Row
abbrev Row : Schema → Type
  | [] => Unit
  | [col] => col.contains.asType
  | col1 :: col2 :: cols => col1.contains.asType × Row (col2::cols)
```

{ref "prod"}[直積型についての最初の節] で説明したように、Leanの直積型とタプルは右結合です。つまり、入れ子になったペアは通常のフラットなタプルと等価です。

テーブルはスキーマを共有する行のリストです：

```anchor Table
abbrev Table (s : Schema) := List (Row s)
```
例えば、山頂の旅日記はスキーマ {anchorName peak}`peak` で表現することができます：

```anchor peak
abbrev peak : Schema := [
  ⟨"name", .string⟩,
  ⟨"location", .string⟩,
  ⟨"elevation", .int⟩,
  ⟨"lastVisited", .int⟩
]
```
本書の著者が訪れた山頂セレクションは通常のタプルのリストとして表示されます：

```anchor mountainDiary
def mountainDiary : Table peak := [
  ("Mount Nebo",       "USA",     3637, 2013),
  ("Moscow Mountain",  "USA",     1519, 2015),
  ("Himmelbjerget",    "Denmark",  147, 2004),
  ("Mount St. Helens", "USA",     2549, 2010)
]
```
別の例は滝とその旅日記です：

```anchor waterfall
abbrev waterfall : Schema := [
  ⟨"name", .string⟩,
  ⟨"location", .string⟩,
  ⟨"lastVisited", .int⟩
]
```

```anchor waterfallDiary
def waterfallDiary : Table waterfall := [
  ("Multnomah Falls", "USA", 2018),
  ("Shoshone Falls",  "USA", 2014)
]
```

## 再訪：再帰とユニバースについて
%%%
tag := "recursion-universes-revisited"
%%%

行をタプルを使って便利に構造化することには次のような代償が伴います：すなわち {anchorName Row}`Row` が2つの基本ケースを別々に扱うということは、型に {anchorName Row}`Row` を使用しコード（つまりスキーマ）に対して再帰的に定義される関数も同じように区別する必要があるということです。このことが問題になるケースの一例として、スキーマに対する再帰を使用して行が等しいかどうかをチェックする関数を定義する同値チェックが挙げられます。以下の例はLeanの型チェッカを通過しません：
```anchor RowBEqRecursion
def Row.bEq (r1 r2 : Row s) : Bool :=
  match s with
  | [] => true
  | col::cols =>
    match r1, r2 with
    | (v1, r1'), (v2, r2') =>
      v1 == v2 && bEq r1' r2'
```
```anchorError RowBEqRecursion
Type mismatch
  (v1, r1')
has type
  ?m.10 × ?m.11
but is expected to have type
  Row (col :: cols)
```
問題はパターン {anchorTerm RowBEqRecursion}`col :: cols` が行の型を十分に絞り込めないことです。これはLeanが {anchorName Row}`Row` の定義にある要素が1つのパターン {anchorTerm Row}`[col]` と {anchorTerm Row}`col1 :: col2 :: cols` のどちらがマッチしたかを判断できないためで、{anchorName Row}`Row` の呼び出しはペアの型まで計算されません。解決策は {anchorName RowBEq}`Row.bEq` の定義における {anchorName Row}`Row` の構造を鏡写しにすることです：

```anchor RowBEq
def Row.bEq (r1 r2 : Row s) : Bool :=
  match s with
  | [] => true
  | [_] => r1 == r2
  | _::_::_ =>
    match r1, r2 with
    | (v1, r1'), (v2, r2') =>
      v1 == v2 && bEq r1' r2'

instance : BEq (Row s) where
  beq := Row.bEq
```

別の文脈とは異なり、型の中に出現する関数はその入出力の挙動だけから考察することはできません。このような型を使用するプログラムは、その構造が型のパターンマッチや再帰的な挙動と一致させるために型レベルの関数で使用されるアルゴリズムをそのまま映すことを強制されます。依存型を使ったプログラミングのスキルの大部分は適切な計算動作を持つ適切な型レベル関数を選定することが占めています。

## カラムへのポインタ
%%%
tag := "column-pointers"
%%%

Some queries only make sense if a schema contains a particular column.
For example, a query that returns mountains with an elevation greater than 1000 meters only makes sense in the context of a schema with an {anchorTerm peak}`"elevation"` column that contains integers.
One way to indicate that a column is contained in a schema is to provide a pointer directly to it, and defining the pointer as an indexed family makes it possible to rule out invalid pointers.

あるカラムがスキーマに存在するには2つの方法があります：スキーマの先頭にあるか、その後続に存在するかです。結果的にカラムがスキーマの後続にある場合、それはスキーマの後続リストの先頭になります。

{anchorName HasCol}`HasCol` 添字族はこの仕様をLeanの実装に翻訳したものです：

```anchor HasCol
inductive HasCol : Schema → String → DBType → Type where
  | here : HasCol (⟨name, t⟩ :: _) name t
  | there : HasCol s name t → HasCol (_ :: s) name t
```
この族の3つの引数はスキーマ、カラム名、そしてその型です。3つとも添字ですが、引数を列名と型の後にスキーマが来るように並べ替えると、名前と型をパラメータにすることができます。コンストラクタ {anchorName HasCol}`here` はスキーマがカラム {anchorTerm HasCol}`⟨name, t⟩` から始まっている場合に使用できます；つまりこれはスキーマの最初のカラムへのポインタであり、最初のカラムが期待する名前と型を持つ場合にのみ使用できます。コンストラクタ {anchorName HasCol}`there` はある小さいスキーマへのポインタを、このスキーマに1つカラムを追加したスキーマへのポインタに変換します。

Because {anchorTerm peak}`"elevation"` is the third column in {anchorName peak}`peak`, it can be found by looking past the first two columns with {anchorName HasCol}`there`, after which it is the first column.
In other words, to satisfy the type {anchorTerm peakElevationInt}`HasCol peak "elevation" .int`, use the expression {anchorTerm peakElevationInt}`.there (.there .here)`.
One way to think about {anchorName HasCol}`HasCol` is as a kind of decorated {anchorName Naturals}`Nat`—{anchorName Naturals}`zero` corresponds to {anchorName HasCol}`here`, and {anchorName Naturals}`succ` corresponds to {anchorName HasCol}`there`.
The extra type information makes it impossible to have off-by-one errors.

あるスキーマの特定のカラムへのポインタによってそのカラムの値を行から抽出することができます：

```anchor Rowget
def Row.get (row : Row s) (col : HasCol s n t) : t.asType :=
  match s, col, row with
  | [_], .here, v => v
  | _::_::_, .here, (v, _) => v
  | _::_::_, .there next, (_, r) => get r next
```
最初のステップはスキーマのパターンマッチです。というのも、これによって行がタプルか単一の値であるかが決定されるからです。{anchorName HasCol}`HasCol` が利用可能であり、{anchorName HasCol}`HasCol` のコンストラクタはどちらも空でないスキーマを指定しているため、空のスキーマに対するケースは不要です。もしスキーマにカラムが1つしかない場合、ポインタはそのカラムを指す必要があるため、{anchorName HasCol}`HasCol` の {anchorName HasCol}`here` コンストラクタのみをマッチさせる必要があります。スキーマに2つ以上列がある場合は、値が行の先頭にいる場合である {anchorName HasCol}`here` のケースと、再帰呼び出しが用いられる {anchorName HasCol}`there` のケースが必要です。{anchorName HasCol}`HasCol` 型はそのカラムが行に存在することを保証しているため、{anchorName Rowget}`Row.get` は {anchorName nullable}`Option` を返す必要はありません。

{anchorName HasCol}`HasCol` は2つの役割を演じています：
 1. 特定の名前と型のカラムがスキーマに存在するという_根拠_としての機能。

 2. そのカラムに紐づく値を行から探すために用いられる_データ_としての機能。

1つ目の役割である根拠は命題の使われ方と似ています。添字族 {anchorName HasCol}`HasCol` の定義は与えられたカラムが存在する根拠としての要点の指定として読むことができます。しかし、命題とは異なり、{anchorName HasCol}`HasCol` のどのコンストラクタが使われたかは重要です。2つ目の役割として、コンストラクタは {anchorName Naturals}`Nat` のようにコレクション内のデータを見つけるために使用されます。添字族を使用したプログラミングでは、両方の視点を流暢に切り替える能力が必要である場合がよくあります。

## 副スキーマ
%%%
tag := "subschemas"
%%%

関係代数における重要な操作の1つとして、テーブルや行をより小さなスキーマにする_射影_（projection）があります。この小さくなったスキーマに含まれないすべてのカラムは忘れ去られます。射影が意味を持つためには、小さくなったスキーマは大きいスキーマの副スキーマでなければなりません。副スキーマとは小さくなったスキーマのすべてのカラムが大きいスキーマに存在していることを指します。{anchorName HasCol}`HasCol` によって失敗することのない行からの単一カラムの検索を書くことができるように、副スキーマの関係を添字族として表現することで失敗することのない射影関数を書くことができます。

あるスキーマが別のスキーマの副スキーマになる方法は、添字族として定義できます。基本的な考え方は、小さい方のスキーマのカラムがすべて大きい方に含まれている場合に小さい方が大きい方の副スキーマであるというものです。もし小さい方のスキーマが空であれば、これは確実に大きい方の副スキーマとなります。これをコンストラクタ {anchorName Subschema}`nil` で表現します。もし小さい方のスキーマにカラムがある場合、そのカラムが大きい方に存在し、かつそれを除いたすべてのカラムからなる副スキーマも大きい方の副スキーマでなければなりません。これはコンストラクタ {anchorName Subschema}`cons` で表現されます。

```anchor Subschema
inductive Subschema : Schema → Schema → Type where
  | nil : Subschema [] bigger
  | cons :
      HasCol bigger n t →
      Subschema smaller bigger →
      Subschema (⟨n, t⟩ :: smaller) bigger
```
言い換えると、{anchorName Subschema}`Subschema` は小さい方のスキーマの各カラムに大きい方のスキーマでの位置を表す {anchorName HasCol}`HasCol` を割り当てます。

スキーマ {anchorName travelDiary}`travelDiary` は {anchorName peak}`peak` と {anchorName waterfall}`waterfall` の両方に共通するフィールドを表します：

```anchor travelDiary
abbrev travelDiary : Schema :=
  [⟨"name", .string⟩, ⟨"location", .string⟩, ⟨"lastVisited", .int⟩]
```
これは明らかに {anchorName peak}`peak` の副スキーマで、次の例のように示されます：

```anchor peakDiarySub
example : Subschema travelDiary peak :=
  .cons .here
    (.cons (.there .here)
      (.cons (.there (.there (.there .here))) .nil))
```
However, code like this is difficult to read and difficult to maintain.
One way to improve it is to instruct Lean to write the {anchorName Subschema}`Subschema` and {anchorName HasCol}`HasCol` constructors automatically.
This can be done using the tactic feature that was introduced in {ref "props-proofs-indexing"}[the Interlude on propositions and proofs].
That interlude uses {kw}`by decide` and {kw}`by simp` to provide evidence of various propositions.

今回の文脈では、2つのタクティクが有効です：
 * The {kw}`constructor` tactic instructs Lean to solve the problem using the constructor of a datatype.
 * The {kw}`repeat` tactic instructs Lean to repeat a tactic over and over until it either fails or the proof is finished.

次の例では、{kw}`by constructor` は {anchorName peakDiarySub}`.nil` と書くのと同じ効果があります：

```anchor emptySub
example : Subschema [] peak := by constructor
```
しかし、ちょっとでも複雑なもので同じタクティクを試すと失敗します：
```anchor notDone
example : Subschema [⟨"location", .string⟩] peak := by constructor
```
```anchorError notDone
unsolved goals
case a
⊢ HasCol peak "location" DBType.string

case a
⊢ Subschema [] peak
```
Errors that begin with {lit}`unsolved goals` describe tactics that failed to completely build the expressions that they were supposed to.
In Lean's tactic language, a _goal_ is a type that a tactic is to fulfill by constructing an appropriate expression behind the scenes.
In this case, {kw}`constructor` caused {anchorName SubschemaNames}`Subschema.cons` to be applied, and the two goals represent the two arguments expected by {anchorName Subschema}`cons`.
Adding another instance of {kw}`constructor` causes the first goal ({anchorTerm SubschemaNames}`HasCol peak "location" DBType.string`) to be addressed with {anchorName SubschemaNames}`HasCol.there`, because {anchorName peak}`peak`'s first column is not {anchorTerm SubschemaNames}`"location"`:
```anchor notDone2
example : Subschema [⟨"location", .string⟩] peak := by
  constructor
  constructor
```
```anchorError notDone2
unsolved goals
case a
⊢ HasCol
  [{ name := "location", contains := DBType.string }, { name := "elevation", contains := DBType.int },
    { name := "lastVisited", contains := DBType.int }]
  "location" DBType.string

case a
⊢ Subschema [] peak
```
しかし、3つ目の {kw}`constructor` を追加すると、{anchorName SubschemaNames}`HasCol.here` が適用されるため、1つ目のゴールが解決されます：
```anchor notDone3
example : Subschema [⟨"location", .string⟩] peak := by
  constructor
  constructor
  constructor
```
```anchorError notDone3
unsolved goals
case a
⊢ Subschema [] peak
```
4つ目の {kw}`constructor` のインスタンスによってゴール {anchorTerm SubschemaNames}`Subschema peak []` が解決されます：

```anchor notDone4
example : Subschema [⟨"location", .string⟩] peak := by
  constructor
  constructor
  constructor
  constructor
```
実際に、タクティクを使わずに書いたものにも4つのコンストラクタが存在します：

```anchor notDone5
example : Subschema [⟨"location", .string⟩] peak :=
  .cons (.there .here) .nil
```

{kw}`constructor` の適切な書く回数を試して見つける代わりに、{kw}`repeat` タクティクを使うことで {kw}`constructor` が機能しつづける限り試し続けるようにLeanに依頼することができます：

```anchor notDone6
example : Subschema [⟨"location", .string⟩] peak := by repeat constructor
```
この柔軟なバージョンはより興味のある {anchorName Subschema}`Subschema` の問題にも対応します：

```anchor subschemata
example : Subschema travelDiary peak := by repeat constructor

example : Subschema travelDiary waterfall := by repeat constructor
```

うまくいくまでやみくもにコンストラクタを試すアプローチは {anchorName Naturals}`Nat` や {anchorTerm misc}`List Bool` のような型にはあまり役に立ちません。これは式が {anchorName Naturals}`Nat` 型を持っているからと言っても、結局のところそれが_正しい_ {anchorName Naturals}`Nat` であるとは限らないからです。しかし {anchorName HasCol}`HasCol` や {anchorName Subschema}`Subschema` のような型では添字によって十分制約されているため、コンストラクタはただ1つしか適用できません。これはそのプログラムの中身自体にはあまり面白みがなく、コンピュータは正しいものを選ぶことができるということです。

あるスキーマが別のスキーマの副スキーマである場合、大きい方のスキーマにカラムを追加して拡張したより大きなスキーマの副スキーマでもあります。この事実は関数定義として捉えることができます。{anchorName SubschemaAdd}`Subschema.addColumn` は {anchorName SubschemaAdd}`smaller` が {anchorName SubschemaAdd}`bigger` の副スキーマである根拠を取り、{anchorName SubschemaAdd}`smaller` が {anchorTerm SubschemaAdd}`c :: bigger` 、すなわちカラムが追加された {anchorName SubschemaAdd}`bigger` の副スキーマであるという根拠を返します：

```anchor SubschemaAdd
def Subschema.addColumn :
    Subschema smaller bigger →
    Subschema smaller (c :: bigger)
  | .nil  => .nil
  | .cons col sub' => .cons (.there col) sub'.addColumn
```
A subschema describes where to find each column from the smaller schema in the larger schema.
{anchorName SubschemaAdd}`Subschema.addColumn` must translate these descriptions from the original larger schema into the extended larger schema.
In the {anchorName Subschema}`nil` case, the smaller schema is {lit}`[]`, and {anchorName Subschema}`nil` is also evidence that {lit}`[]` is a subschema of {anchorTerm SubschemaAdd}`c :: bigger`.
In the {anchorName Subschema}`cons` case, which describes how to place one column from {anchorName SubschemaAdd}`smaller` into {anchorName SubschemaAdd}`bigger`, the placement of the column needs to be adjusted with {anchorName HasCol}`there` to account for the new column {anchorName SubschemaAdd}`c`, and a recursive call adjusts the rest of the columns.

Another way to think about {anchorName Subschema}`Subschema` is that it defines a _relation_ between two schemas—the existence of an expression  with type {anchorTerm misc}`Subschema smaller bigger` means that {anchorTerm misc}`(smaller, bigger)` is in the relation.
This relation is reflexive, meaning that every schema is a subschema of itself:

```anchor SubschemaSame
def Subschema.reflexive : (s : Schema) → Subschema s s
  | [] => .nil
  | _ :: cs => .cons .here (reflexive cs).addColumn
```


## 行の射影
%%%
tag := "projecting-rows"
%%%

{anchorName RowProj}`s'` が {anchorName RowProj}`s` の副スキーマであるという根拠をもとに、{anchorName RowProj}`s` の行を {anchorName RowProj}`s'` の行に射影することができます。これは {anchorName RowProj}`s'` が {anchorName RowProj}`s` の副スキーマであるという根拠を用いて行われ、{anchorName RowProj}`s'` の各列が {anchorName RowProj}`s` のどこにあるかを説明します。{anchorName RowProj}`s'` の新しい行は、古い行の適切な位置から値を取り出すことで1列ずつ構築されます。

この射影を行う関数 {anchorName RowProj}`Row.project` には3つの場合分けが存在しており、それぞれ {anchorName RowProj}`Row` 自体のケースに対応しています。{anchorName Rowget}`Row.get` と {anchorName RowProj}`Subschema` の引数の各 {anchorName HasCol}`HasCol` を使用して射影された行を構築します：

```anchor RowProj
def Row.project (row : Row s) : (s' : Schema) → Subschema s' s → Row s'
  | [], .nil => ()
  | [_], .cons c .nil => row.get c
  | _::_::_, .cons c cs => (row.get c, row.project _ cs)
```


# 条件と選択
%%%
tag := "conditions-and-selection"
%%%

射影はテーブルから不要な列を除外しますが、クエリでは不要な行も除外できなければなりません。この操作は_選択_（selection）と呼ばれます。選択はどの行が必要かを表現する手段があることが前提になります。

今回のクエリ言語の例ではSQLの {lit}`WHERE` 節で記述するものと同じような式を持ちます。式は添字族 {anchorName DBExpr}`DBExpr` で表現されます。式はデータベースのカラムを参照することができますが、式内の異なる部分式はすべて同じスキーマを持つため、{anchorName DBExpr}`DBExpr` はスキーマをパラメータとして受け取ります。さらに、各式には型があり、それが変化することで添字になります：

```anchor DBExpr
inductive DBExpr (s : Schema) : DBType → Type where
  | col (n : String) (loc : HasCol s n t) : DBExpr s t
  | eq (e1 e2 : DBExpr s t) : DBExpr s .bool
  | lt (e1 e2 : DBExpr s .int) : DBExpr s .bool
  | and (e1 e2 : DBExpr s .bool) : DBExpr s .bool
  | const : t.asType → DBExpr s t
```
{anchorName DBExpr}`col` コンストラクタはデータベースのカラムへの参照を表します。{anchorName DBExpr}`eq` コンストラクタは2つの式の同値を確かめ、{anchorName DBExpr}`lt` は片方の式がもう片方未満であることをチェック、{anchorName DBExpr}`and` は論理積、{anchorName DBExpr}`const` は何らかの型の定数値を表します。

例えば {anchorName peak}`peak` の式として、{lit}`elevation` カラムが1000より大きく、かつその場所が {anchorTerm mountainDiary}`"Denmark"` であることをチェックするものは次のように書けます：

```anchor tallDk
def tallInDenmark : DBExpr peak .bool :=
  .and (.lt (.const 1000) (.col "elevation" (by repeat constructor)))
       (.eq (.col "location" (by repeat constructor)) (.const "Denmark"))
```
これはやや煩雑です。特に、カラムへの参照に {anchorTerm tallDk}`by repeat constructor` の定型的な呼び出しが含まれています。_マクロ_（macro）と呼ばれるLeanの機能によってこのような定型文を排除することで式を読みやすくしてくれます：

```anchor cBang
macro "c!" n:term : term => `(DBExpr.col $n (by repeat constructor))
```
この宣言は {kw}`c!` というキーワードをLeanに追加し、{kw}`c!` のインスタンスに続く式を、対応する {anchorTerm cBang}`DBExpr.col` 構文で置き換えるように指示しています。ここで、{anchorName cBang}`term` はLeanの式を表しており、コマンドやタクティクなどの言語の一部を表しているわけではありません。LeanのマクロはC言語のプリプロセッサマクロ（CPP）に少し似ていますが、言語への統合が進んでおり、CPPの落とし穴のいくつかを自動的に避けることができます。実は、このマクロはSchemeやRacketのマクロと非常に密接な関係があります。

このマクロを使うと、式はもっと読みやすくなります：

```anchor tallDkBetter
def tallInDenmark : DBExpr peak .bool :=
  .and (.lt (.const 1000) (c! "elevation"))
       (.eq (c! "location") (.const "Denmark"))
```

与えられた行に対応する式の値を見つけるには、{anchorName Rowget}`Row.get` を使用してカラム参照を抽出し、他のすべての式の値に関するLeanの操作に委譲します：

```anchor DBExprEval
def DBExpr.evaluate (row : Row s) : DBExpr s t → t.asType
  | .col _ loc => row.get loc
  | .eq e1 e2  => evaluate row e1 == evaluate row e2
  | .lt e1 e2  => evaluate row e1 < evaluate row e2
  | .and e1 e2 => evaluate row e1 && evaluate row e2
  | .const v => v
```

コペンハーゲン地域で最も高い丘であるValby Bakkeについての式を評価すると、Valby Bakkeの標高は海抜1km未満であるため {anchorName misc}`false` が返されます：
```anchor valbybakke
#eval tallInDenmark.evaluate ("Valby Bakke", "Denmark", 31, 2023)
```
```anchorInfo valbybakke
false
```
これを標高1230mの架空の山で評価すると {anchorName misc}`true` が返されます：
```anchor fakeDkBjerg
#eval tallInDenmark.evaluate ("Fictional mountain", "Denmark", 1230, 2023)
```
```anchorInfo fakeDkBjerg
true
```
アメリカのアイダホ州の最高峰で評価すると、アイダホはデンマークの一部ではないため、{anchorName misc}`false` が返されます：
```anchor borah
#eval tallInDenmark.evaluate ("Mount Borah", "USA", 3859, 1996)
```
```anchorInfo borah
false
```

# クエリ
%%%
tag := "typed-query-language"
%%%

クエリ言語は関係代数に基づいています。テーブルに加え、以下の演算子があります：
 1. The union of two expressions that have the same schema combines the rows that result from two queries
 2. The difference of two expressions that have the same schema removes rows found in the second result from the rows in the first result
 3. Selection by some criterion filters the result of a query according to an expression
 4. Projection into a subschema, removing columns from the result of a query
 5. Cartesian product, combining every row from one query with every row from another
 6. Renaming a column in the result of a query, which modifies its schema
 7. Prefixing all columns in a query with a name

厳密には最後の演算子は必要ではありませんが、言語をより便利に使うことができます。

繰り返しになりますが、クエリは添字族で表現されます：

```anchor Query
inductive Query : Schema → Type where
  | table : Table s → Query s
  | union : Query s → Query s → Query s
  | diff : Query s → Query s → Query s
  | select : Query s → DBExpr s .bool → Query s
  | project :
    Query s → (s' : Schema) →
    Subschema s' s →
    Query s'
  | product :
    Query s1 → Query s2 →
    disjoint (s1.map Column.name) (s2.map Column.name) →
    Query (s1 ++ s2)
  | renameColumn :
    Query s → (c : HasCol s n t) → (n' : String) →
    !((s.map Column.name).contains n') →
    Query (s.renameColumn c n')
  | prefixWith :
    (n : String) → Query s →
    Query (s.map fun c => {c with name := n ++ "." ++ c.name})
```
{anchorName Query}`select` コンストラクタでは、選択に使用する式がブール値を返す必要があります。{anchorName Query}`product` コンストラクタの型には {anchorName Query}`disjoint` が含まれており、これにより2つのスキーマが同じ名前を持たないことが保証されます：

```anchor disjoint
def disjoint [BEq α] (xs ys : List α) : Bool :=
  not (xs.any ys.contains || ys.any xs.contains)
```
型が期待されるところで {anchorName misc}`Bool` 型の式を使用すると、{anchorName misc}`Bool` から {anchorTerm misc}`Prop` への強制が発火します。命題の根拠が {anchorName misc}`true` に、命題の反論が {anchorName misc}`false` にそれぞれ強制されることから決定可能な命題を真偽値と見なすことができるように、真偽値はその式が {anchorName misc}`true` に等しいことを述べる命題へと強制されます。このライブラリのすべての使用ケースはスキーマがあらかじめ分かっているコンテキストにおいて発生すると考えられるため、この命題は {kw}`by simp` で証明することができます。同様に、{anchorName renameColumn}`renameColumn` コンストラクタは変更予定の新しい名前がスキーマにすでに存在しないことをチェックします。ここでは補助関数 {anchorName renameColumn}`Schema.renameColumn` を使用して、{anchorName HasCol}`HasCol` が指すカラムの名前を変更します：

```anchor renameColumn
def Schema.renameColumn : (s : Schema) → HasCol s n t → String → Schema
  | c :: cs, .here, n' => {c with name := n'} :: cs
  | c :: cs, .there next, n' => c :: renameColumn cs next n'
```

# クエリの実行
%%%
tag := "executing-queries"
%%%

クエリを実行するにはいくつかの補助関数が必要です。クエリの結果はテーブルです；これはつまりクエリ言語の各操作にはテーブルに対応した実装が必要だということです。

## 直積
%%%
tag := "executing-cartesian-product"
%%%

2つのテーブルの直積を取るには、1つ目のテーブルの各行を2つ目のテーブルの各行に追加します。まず、{anchorName Row}`Row` の構造上、行に1つのカラムを追加する場合にスキーマに対して追加結果が素の値かタプルであるかを決定するためのパターンマッチが必要になります。これは一般的な操作であるため、パターンマッチを補助関数にまとめると便利です：

```anchor addVal
def addVal (v : c.contains.asType) (row : Row s) : Row (c :: s) :=
  match s, row with
  | [], () => v
  | c' :: cs, v' => (v, v')
```
2つの行を追加するには1つ目のスキーマと1つ目の行の構造に対しての再帰が必要です。というのも、行の構造はスキーマの構造と同期して進むからです。最初の行が空の場合、追加結果として2つ目の行が返されます。最初の行が単一の値の場合、その値が2つ目の行に追加されます。最初の行が複数の列を含む場合、最初の列の値は、残りの行に対する再帰の結果に追加されます。

```anchor RowAppend
def Row.append (r1 : Row s1) (r2 : Row s2) : Row (s1 ++ s2) :=
  match s1, r1 with
  | [], () => r2
  | [_], v => addVal v r2
  | _::_::_, (v, r') => (v, r'.append r2)
```

{anchorName ListFlatMap}`List.flatMap`, found in the standard library, applies a function that itself returns a list to every entry in an input list, returning the result of appending the resulting lists in order:

```anchor ListFlatMap
def List.flatMap (f : α → List β) : (xs : List α) → List β
  | [] => []
  | x :: xs => f x ++ xs.flatMap f
```
この型シグネチャは {anchorName ListFlatMap}`List.flatMap` が {anchorTerm ListMonad}`Monad List` のインスタンスを実装するのに使えることを示唆しています。実際に、{anchorTerm ListMonad}`pure x := [x]` と共に {anchorName ListFlatMap}`List.flatMap` でモナドが実装されています。しかし、これはあまり便利な {anchorName ListMonad}`Monad` インスタンスではありません。{anchorName ListMonad}`List` モナドは基本的に {anchorName Many (module:=Examples.Monads.Many)}`Many` の亜種であり、ユーザがいくつかの値を要求する前に、探索空間を通して可能な_すべて_のパスを探索します。このようなパフォーマンスの罠があるため、通常 {anchorName ListMonad}`List` 用の {anchorName ListMonad}`Monad` インスタンスを定義するのは良い考えとは言えません。しかし、ここではクエリ言語には返される結果の数を制限する演算子がないため、すべての可能性を組み合わせることが望まれます：

```anchor TableCartProd
def Table.cartesianProduct (table1 : Table s1) (table2 : Table s2) :
    Table (s1 ++ s2) :=
  table1.flatMap fun r1 => table2.map r1.append
```

{anchorName ListProduct (module:=Examples.DependentTypes.Finite)}`List.product` と同じように、別の実装方法として恒等モナドで変更を伴うループを使うことができます：

```anchor TableCartProdOther
def Table.cartesianProduct (table1 : Table s1) (table2 : Table s2) :
    Table (s1 ++ s2) := Id.run do
  let mut out : Table (s1 ++ s2) := []
  for r1 in table1 do
    for r2 in table2 do
      out := (r1.append r2) :: out
  pure out.reverse
```


## 差
%%%
tag := "executing-difference"
%%%

テーブルから不要な行を除外するには、リストと {anchorName misc}`Bool` を返す関数を受け取る {anchorName misc}`List.filter` を使って行えます。これによって関数が {anchorName misc}`true` を返す要素のみを含む新しいリストが返されます。例えば、
```anchorTerm filterA
["Willamette", "Columbia", "Sandy", "Deschutes"].filter (·.length > 8)
```
は以下のように評価されます。
```anchorTerm filterA
["Willamette", "Deschutes"]
```
これは {anchorTerm filterA}`"Columbia"` と {anchorTerm filterA}`"Sandy"` の長さが {anchorTerm filterA}`8` 以下であるからです。テーブルの要素を除外するには補助関数 {anchorName ListWithout}`List.without` を使います：

```anchor ListWithout
def List.without [BEq α] (source banned : List α) : List α :=
  source.filter fun r => !(banned.contains r)
```
クエリを解釈する際に、これは {anchorName Row}`Row` に対する {anchorName BEqDBType}`BEq` インスタンスと共に使用されます。

## 属性名変更
%%%
tag := "executing-renaming-columns"
%%%
行の属性名変更は再帰関数で行われ、該当のカラムが見つかるまで行を走査し、その時点で新しい名前のカラムは古い名前のカラムと同じ値になります：

```anchor renameRow
def Row.rename (c : HasCol s n t) (row : Row s) :
    Row (s.renameColumn c n') :=
  match s, row, c with
  | [_], v, .here => v
  | _::_::_, (v, r), .here => (v, r)
  | _::_::_, (v, r), .there next => addVal v (r.rename next)
```
While this function changes the _type_ of its argument, the actual return value contains precisely the same data as the original argument.
From a run-time perspective, {anchorName renameRow}`Row.rename` is nothing but a slow identity function.
One difficulty in programming with indexed families is that when performance matters, this kind of operation can get in the way.
It takes a very careful, often brittle, design to eliminate these kinds of “re-indexing” functions.

## カラム名への接頭辞の付与
%%%
tag := "executing-prefixing-column-names"
%%%

カラム名に接頭辞を追加することは、属性名変更と非常に似ています。{anchorName prefixRow}`prefixRow` は希望するカラムのみ処理して戻るのではなく、すべてのカラムに対して処理しなければなりません：

```anchor prefixRow
def prefixRow (row : Row s) :
    Row (s.map fun c => {c with name := n ++ "." ++ c.name}) :=
  match s, row with
  | [], _ => ()
  | [_], v => v
  | _::_::_, (v, r) => (v, prefixRow r)
```
これは {anchorName misc}`List.map` と一緒に使うことでテーブルのすべての行に接頭辞を追加することができます。繰り返しになりますが、この関数は値の型を変更するためだけに存在します。

## ピースをひとつにまとめる
%%%
tag := "query-exec-runner"
%%%

これらの補助関数がすべて定義されたなら、クエリを実行するのに必要なのは短い再帰関数だけです：

```anchor QueryExec
def Query.exec : Query s → Table s
  | .table t => t
  | .union q1 q2 => exec q1 ++ exec q2
  | .diff q1 q2 => exec q1 |>.without (exec q2)
  | .select q e => exec q |>.filter e.evaluate
  | .project q _ sub => exec q |>.map (·.project _ sub)
  | .product q1 q2 _ => exec q1 |>.cartesianProduct (exec q2)
  | .renameColumn q c _ _ => exec q |>.map (·.rename c)
  | .prefixWith _ q => exec q |>.map prefixRow
```
コンストラクタの引数の中には実行時に使用されないものもあります。特に、コンストラクタ {anchorName Query}`project` と関数 {anchorName RowProj}`Row.project` は小さい方のスキーマを明示的な引数として受け取りますが、このスキーマが大きい方の副スキーマであるという_根拠_の型にはLeanが自動的に引数を埋めるために十分な情報が含まれています。同様に、{anchorName Query}`product` コンストラクタで必要とされる2つのテーブルが同じカラム名を持たないという事実は {anchorName TableCartProd}`Table.cartesianProduct` では必要ありません。一般的に、依存型はLeanがプログラマの代わりに引数を埋めるための機会を多く提供します。

ドット記法は {anchorName misc}`List.map` や {anchorName misc}`List.filter` 、{anchorName TableCartProd}`Table.cartesianProduct` などの {lit}`Table` と {lit}`List` の両方の名前空間で定義された関数を呼び出すクエリの結果で使用されます。これは {anchorName Table}`Table` が {kw}`abbrev` を使って定義されているためです。型クラス検索と同じように、ドット記法は {kw}`abbrev` で作成された定義を見抜くことができます。

The implementation of {anchorName Query}`select` is also quite concise.
After executing the query {anchorName selectCase}`q`, {anchorName misc}`List.filter` is used to remove the rows that do not satisfy the expression.
{anchorName misc}`List.filter` expects a function from {anchorTerm Table}`Row s` to {anchorName misc}`Bool`, but {anchorName DBExprEval}`DBExpr.evaluate` has type {anchorTerm DBExprEvalType}`Row s → DBExpr s t → t.asType`.
Because the type of the {anchorName Query}`select` constructor requires that the expression have type {anchorTerm Query}`DBExpr s .bool`, {anchorTerm DBExprEvalType}`t.asType` is actually {anchorName misc}`Bool` in this context.

標高が500mを超えるすべての山の高さを求めるクエリは次のように書くことができます：

```anchor Query1
open Query in
def example1 :=
  table mountainDiary |>.select
  (.lt (.const 500) (c! "elevation")) |>.project
  [⟨"elevation", .int⟩] (by repeat constructor)
```

これを実行すると、期待通り整数のリストが返されます：
```anchor Query1Exec
#eval example1.exec
```
```anchorInfo Query1Exec
[3637, 1519, 2549]
```

観光ツアーを計画するためには、ある山と滝のペアをすべて同じ場所に合わせることが妥当かもしれません。これは両方のテーブルの直積を取り、それらが等しい行だけを選び、名前を射影することで実現されます：

```anchor Query2
open Query in
def example2 :=
  let mountain := table mountainDiary |>.prefixWith "mountain"
  let waterfall := table waterfallDiary |>.prefixWith "waterfall"
  mountain.product waterfall (by decide)
    |>.select (.eq (c! "mountain.location") (c! "waterfall.location"))
    |>.project [⟨"mountain.name", .string⟩, ⟨"waterfall.name", .string⟩]
      (by repeat constructor)
```
例で挙げたデータにはアメリカの滝だけが含まれているため、クエリを実行するとアメリカの山と滝のペアが返されます：
```anchor Query2Exec
#eval example2.exec
```
```anchorInfo Query2Exec
[("Mount Nebo", "Multnomah Falls"), ("Mount Nebo", "Shoshone Falls"), ("Moscow Mountain", "Multnomah Falls"),
  ("Moscow Mountain", "Shoshone Falls"), ("Mount St. Helens", "Multnomah Falls"),
  ("Mount St. Helens", "Shoshone Falls")]
```

## 見るかもしれないエラー
%%%
tag := "typed-queries-error-messages"
%%%


多くの潜在的なエラーは {anchorName Query}`Query` の定義によって除外されます。例えば、{anchorTerm Query2}`"mountain.location"` に追加された修飾子を忘れると、コンパイル時にエラーが発生し、{anchorTerm QueryOops1}`c! "location"` がハイライト表示されます：
```anchor QueryOops1
open Query in
def example2 :=
  let mountains := table mountainDiary |>.prefixWith "mountain"
  let waterfalls := table waterfallDiary |>.prefixWith "waterfall"
  mountains.product waterfalls (by simp)
    |>.select (.eq (c! "location") (c! "waterfall.location"))
    |>.project [⟨"mountain.name", .string⟩, ⟨"waterfall.name", .string⟩]
      (by repeat constructor)
```
これは素晴らしいフィードバックです！一方でエラーメッセージの文面から対処法を決めるのはかなり難しいです：
```anchorError QueryOops1
unsolved goals
mountains : Query (List.map (fun c => { name := "mountain" ++ "." ++ c.name, contains := c.contains }) peak) := ⋯
waterfalls : Query (List.map (fun c => { name := "waterfall" ++ "." ++ c.name, contains := c.contains }) waterfall) := ⋯
⊢ HasCol (List.map (fun c => { name := "waterfall" ++ "." ++ c.name, contains := c.contains }) []) "location" ?m.31
```

Similarly, forgetting to add prefixes to the names of the two tables results in an error on {kw}`by decide`, which should provide evidence that the schemas are in fact disjoint:
```anchor QueryOops2
open Query in
def example2 :=
  let mountains := table mountainDiary
  let waterfalls := table waterfallDiary
  mountains.product waterfalls (by decide)
    |>.select (.eq (c! "mountain.location") (c! "waterfall.location"))
    |>.project [⟨"mountain.name", .string⟩, ⟨"waterfall.name", .string⟩]
      (by repeat constructor)
```
This error message is more helpful:
```anchorError QueryOops2
Tactic `decide` proved that the proposition
  disjoint (List.map Column.name peak) (List.map Column.name waterfall) = true
is false
```

Leanのマクロシステムには、クエリに便利な構文を提供するだけでなく、エラーメッセージが有用になるようアレンジするために必要なものもすべて含まれています。残念ながら、Leanマクロを使った言語の実装について説明するのは本書の範囲を超えています。{anchorName Query}`Query` のような添字族はユーザインタフェースというよりは、型付きデータベースの対話ライブラリのコアとして使うことがベストでしょう。

# 演習問題
%%%
tag := "typed-query-exercises"
%%%

## データ
%%%
tag := none
%%%

Define a structure to represent dates. Add it to the {anchorName DBExpr}`DBType` universe and update the rest of the code accordingly. Provide the extra {anchorName DBExpr}`DBExpr` constructors that seem to be necessary.

## nullable型
%%%
tag := none
%%%

次のような構造体でデータベースの型を表現することで、クエリ言語にnullableなカラムのサポートを追加してください：
```anchor nullable
structure NDBType where
  underlying : DBType
  nullable : Bool

abbrev NDBType.asType (t : NDBType) : Type :=
  if t.nullable then
    Option t.underlying.asType
  else
    t.underlying.asType
```

Use this type in place of {anchorName DBExpr}`DBType` in {anchorName Schema}`Column` and {anchorName DBExpr}`DBExpr`, and look up SQL's rules for {lit}`NULL` and comparison operators to determine the types of {anchorName DBExpr}`DBExpr`'s constructors.

## タクティクの実験
%%%
tag := none
%%%


What is the result of asking Lean to find values of the following types using {kw}`by repeat constructor`? Explain why each gives the result that it does.
 * {anchorName Naturals}`Nat`
 * {anchorTerm misc}`List Nat`
 * {anchorTerm misc}`Vect Nat 4`

 * {anchorTerm misc}`Row []`
 * {anchorTerm misc}`Row [⟨"price", .int⟩]`
 * {anchorTerm misc}`Row peak`
 * {anchorTerm misc}`HasCol [⟨"price", .int⟩, ⟨"price", .int⟩] "price" .int`
