module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Classes"

set_option pp.rawOnError true



#doc (Manual) "型クラスと多相性" =>
%%%
tag := "tc-polymorphism"
file := "Type-Classes-and-Polymorphism"
%%%

与えられた関数の_任意の_オーバーロードにおいて動作するような関数を書くと便利です。例えば、{anchorTerm printlnType}`IO.println` は {anchorTerm printlnType}`ToString` のインスタンスを持つすべての型で動作します。これを実現するには対象のインスタンスを角括弧で囲むことが必要とされ、実際に {anchorTerm printlnType}`IO.println` の型は {anchorTerm printlnType}`{α : Type} → [ToString α] → α → IO Unit` となっています。この型は {anchorTerm printlnType}`IO.println` が受け取る {anchorTerm printlnType}`α` 型の引数を Lean によって自動的に決定され、{anchorTerm printlnType}`α` に対して利用可能な {anchorTerm printlnType}`ToString` インスタンスがなければならないことを表しています。この関数は {anchorTerm printlnType}`IO` アクションを返します。


# 多相関数の型のチェック
%%%
tag := "checking-polymorphic-types"
%%%

暗黙の引数を取る関数や型クラスを使用する関数の型をチェックするにはいくつか追加の構文を利用する必要があります。単純に以下のように書くと
```anchor printlnMetas
#check (IO.println)
```
メタ変数を伴った以下の型を出力します：
```anchorInfo printlnMetas
IO.println : ?m.2620 → IO Unit
```
Leanは暗黙の引数の発見に最善を尽くしますが、それでもメタ変数が存在するということから、暗黙の引数発見のために十分な型情報をまだ発見していないことを示しています。関数シグネチャを理解するために、関数名の前にアットマーク（ {anchorTerm printlnNoMetas}`@` ）を付けてこの機能を抑制することができます：
```anchor printlnNoMetas
#check @IO.println
```
```anchorInfo printlnNoMetas
@IO.println : {α : Type u_1} → [ToString α] → α → IO Unit
```
{lit}`Type` の後に {lit}`u_1` が続いていますが、これはまだ紹介していない Lean の機能を使用しています。今時点ではこれらの {lit}`Type` へのパラメータは無視してください。

# 暗黙のインスタンスを取る多相関数の定義
%%%
tag := "defining-polymorphic-functions-with-instance-implicits"
%%%

:::paragraph
リストの要素をすべて足し合わせる関数は2つのインスタンスを必要とします：{moduleName}`Add` は要素を足すためのもので、{anchorTerm ListSum}`0` に対する {moduleName}`OfNat` インスタンスは空のリストに対しての戻り値です：

```anchor ListSum
def List.sumOfContents [Add α] [OfNat α 0] : List α → α
  | [] => 0
  | x :: xs => x + xs.sumOfContents
```
この関数は、{anchorTerm ListSumZ}`Zero α` の要件を使って {anchorTerm ListSum}`OfNat α 0` の代わりに定義することもできます。どちらも同等ですが、{anchorTerm ListSumZ}`Zero α` の方が読みやすい場合があります：

```anchor ListSumZ
def List.sumOfContents [Add α] [Zero α] : List α → α
  | [] => 0
  | x :: xs => x + xs.sumOfContents
```
:::

:::paragraph

この関数は {anchorTerm fourNats}`Nat` のリストに対して使うことができます：

```anchor fourNats
def fourNats : List Nat := [1, 2, 3, 4]
```
```anchor fourNatsSum
#eval fourNats.sumOfContents
```
```anchorInfo fourNatsSum
10
```
しかし {anchorTerm fourPos}`Pos` の数値のリストに対しては使えません：

```anchor fourPos
def fourPos : List Pos := [1, 2, 3, 4]
```
```anchor fourPosSum
#eval fourPos.sumOfContents
```
```anchorError fourPosSum
failed to synthesize instance of type class
  Zero Pos

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
この関数は Lean の標準ライブラリに含まれており、{moduleName}`List.sum` と呼ばれています。

:::

角括弧で囲まれた必須なインスタンスの指定は_暗黙のインスタンス_（instance implicit）と呼ばれます。裏側では、すべての型クラスはオーバーロードされた演算ごとのフィールドを持つ構造体として定義されています。インスタンスはその構造体の値であり、各フィールドには具体的な実装が含まれています。呼び出し先では、Leanが各暗黙引数のインスタンスに渡す値を見つける責任を負います。通常の暗黙引数と暗黙のインスタンス引数の最も重要な違いは、Leanが引数の値を見つけるために使用する戦略です。通常の暗黙引数の場合、Leanは_ユニフィケーション_（unification）と呼ばれるテクニックを使って、プログラムが型チェッカをパスできるような一意の引数の値を見つけます。このプロセスは関数の定義と呼び出しにかかわる特定の型にのみ依存します。暗黙のインスタンスの場合、Leanはこの代わりにインスタンスの値についての組み込みテーブルを参照します。

{anchorName OfNatPos}`Pos` に対する {anchorTerm OfNatPos}`OfNat` のインスタンスが自然数 {anchorName OfNatPos}`n` を自動的な暗黙の引数として取っていたように、インスタンスもインスタンス自身の暗黙の引数を取ることができます。{ref "polymorphism"}[「多相性」節] では、多相なポイント型を紹介しました：

```anchor PPoint
structure PPoint (α : Type) where
  x : α
  y : α
```
点の足し算を考える際には、その中にある {anchorName PPoint}`x` フィールドと {anchorName PPoint}`y` フィールド同士を足し算する必要があります。したがって、{anchorName AddPPoint}`PPoint` の {anchorName AddPPoint}`Add` インスタンスには、これらのフィールドの型がどういうものであってもそれ自体にも {anchorName AddPPoint}`Add` インスタンスが必要になります。言い換えると、{anchorName AddPPoint}`PPoint` の {anchorName AddPPoint}`Add` インスタンスには、さらに {anchorName AddPPoint}`α` の {anchorName AddPPoint}`Add` インスタンスが必要になります：

```anchor AddPPoint
instance [Add α] : Add (PPoint α) where
  add p1 p2 := { x := p1.x + p2.x, y := p1.y + p2.y }
```
Leanが2つの点の足し算に遭遇すると、まずこのインスタンスを検索して見つけます。そして、{anchorTerm AddPPoint}`Add α` インスタンスをさらに検索します。

このようにして構築されるインスタンスの値は、型クラスの構造体型としての値です。再帰的なインスタンスの探索に成功すると、さらに別の構造体の値への参照を持つ構造体の値が得られます。{anchorTerm AddPPointNat}`Add (PPoint Nat)` のインスタンスはこの過程で見つかった {anchorTerm AddPPointNat}`Add Nat` のインスタンスへの参照を持ちます。

この再帰的な探索プロセスは、型クラスが単なるオーバーロードされた関数よりもはるかに大きなパワーを提供することを意味します。多相なインスタンスのライブラリは、コンパイラが独自に組み立てるコードを組むためのブロックの集合であり、必要な型以外は何も与えられていません。インスタンスを引数に取る多相関数は、型クラスの機構に対して、裏側で補助関数を組み立てるように潜在的に要求しています。APIのクライアントは、必要な部分をすべて手作業で組み立てる負担から解放されます。


# メソッドと暗黙の引数
%%%
tag := "method-implicit-params"
%%%

{anchorTerm ofNatType}`OfNat.ofNat` の型は意外に思われるかもしれません。これは {anchorTerm ofNatType}`: {α : Type} → (n : Nat) → [OfNat α n] → α` であり、{anchorTerm ofNatType}`Nat` の引数 {anchorTerm ofNatType}`n` は明示的な関数のパラメータとして渡されます。しかし、メソッドの宣言においては {anchorName OfNat}`ofNat` は単に {anchorName ofNatType}`α` 型を持ちます。このように一見矛盾しているように見えるのは、型クラスを宣言すると実際には以下のものが生成されるからです：

 * 各オーバーロードされた演算の実装を持った構造体型
 * クラスと同じ名前の名前空間
 * 各メソッドについて、インスタンスから実装を読んでくるためのクラスの名前空間にある関数

これは新しい構造体を宣言すると、アクセサ関数も宣言されるのと似ています。主な違いは、構造体のアクセサが構造体の値を明示的なパラメータとして受け取る点です。一方、型クラスのメソッドはインスタンスの値を暗黙のインスタンスとして受け取り、Lean が自動的に判定します。

Lean がインスタンスを見つけるためには、そのインスタンスのパラメータが利用可能でなければなりません。これは型クラスへの各パラメータが、メソッドのパラメータとしてインスタンスの前に現れなければならないことを意味します。これらのパラメータを暗黙的にすると、Lean がその値を発見する作業を行ってくれるためとても便利です。例えば、{anchorTerm addType}`Add.add` は {anchorTerm addType}`{α : Type} → [Add α] → α → α → α` という型を持っています。この場合、{anchorTerm addType}`Add.add` の引数がユーザが意図した型に関する情報を提供するため、型パラメータ {anchorTerm addType}`α` は暗黙に指定することができます。この型を使用して {anchorTerm addType}`Add` インスタンスを検索することができます。

しかし {anchorName ofNatType}`OfNat.ofNat` の場合、デコードされる特定の {moduleName}`Nat` リテラルはほかのパラメータの型の一部として現れません。これは、仮に Lean が暗黙のパラメータ {anchorName ofNatType}`n` を解釈しようとすると、使用する情報がないことを意味します。その結果、非常に不便なAPIになってしまいます。したがってこのような場合、Lean はクラスのメソッドに明示的なパラメータを使用します。



# 演習問題
%%%
tag := "type-class-polymorphism-exercises"
%%%

## 偶数値リテラル
%%%
tag := none
%%%


{ref "even-numbers-ex"}[前節の練習問題] に出てきた偶数データ型用の {anchorName ofNatType}`OfNat` のインスタンスを再帰的なインスタンス探索を使って書いてください。

## 再帰的なインスタンス探索の深さ
%%%
tag := none
%%%

Leanのコンパイラが再帰的なインスタンス探索を試みる回数には上限があります。これは前の練習問題で定義した偶数リテラルのサイズに制限を設けます。実験的にその制限を確認してみてください。
