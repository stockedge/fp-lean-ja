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

It can be useful to write functions that work for _any_ overloading of a given function.
For example, {anchorTerm printlnType}`IO.println` works for any type that has an instance of {anchorTerm printlnType}`ToString`.
This is indicated using square brackets around the required instance: the type of {anchorTerm printlnType}`IO.println` is {anchorTerm printlnType}`{α : Type} → [ToString α] → α → IO Unit`.
This type says that {anchorTerm printlnType}`IO.println` accepts an argument of type {anchorTerm printlnType}`α`, which Lean should determine automatically, and that there must be a {anchorTerm printlnType}`ToString` instance available for {anchorTerm printlnType}`α`.
It returns an {anchorTerm printlnType}`IO` action.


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
There is a {lit}`u_1` after {lit}`Type`, which uses a feature of Lean that has not yet been introduced.
For now, ignore these parameters to {lit}`Type`.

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
This function can be also defined with a {anchorTerm ListSumZ}`Zero α` requirement instead of {anchorTerm ListSum}`OfNat α 0`.
Both are equivalent, but {anchorTerm ListSumZ}`Zero α` can be easier to read:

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
The Lean standard library includes this function, where it is called {moduleName}`List.sum`.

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

The type of {anchorTerm ofNatType}`OfNat.ofNat` may be surprising.
It is {anchorTerm ofNatType}`: {α : Type} → (n : Nat) → [OfNat α n] → α`, in which the {anchorTerm ofNatType}`Nat` argument {anchorTerm ofNatType}`n` occurs as an explicit function parameter.
In the declaration of the method, however, {anchorName OfNat}`ofNat` simply has type {anchorName ofNatType}`α`.
This seeming discrepancy is because declaring a type class really results in the following:

 * A structure type to contain the implementation of each overloaded operation
 * A namespace with the same name as the class
 * For each method, a function in the class's namespace that retrieves its implementation from an instance

This is analogous to the way that declaring a new structure also declares accessor functions.
The primary difference is that a structure's accessors take the structure value as an explicit parameter, while the type class methods take the instance value as an instance implicit to be found automatically by Lean.

In order for Lean to find an instance, its parameters must be available.
This means that each parameter to the type class must be a parameter to the method that occurs before the instance.
It is most convenient when these parameters are implicit, because Lean does the work of discovering their values.
For example, {anchorTerm addType}`Add.add` has the type {anchorTerm addType}`{α : Type} → [Add α] → α → α → α`.
In this case, the type parameter {anchorTerm addType}`α` can be implicit because the arguments to {anchorTerm addType}`Add.add` provide information about which type the user intended.
This type can then be used to search for the {anchorTerm addType}`Add` instance.

In the case of {anchorName ofNatType}`OfNat.ofNat`, however, the particular {moduleName}`Nat` literal to be decoded does not appear as part of any other parameter's type.
This means that Lean would have no information to use when attempting to figure out the implicit parameter {anchorName ofNatType}`n`.
The result would be a very inconvenient API.
Thus, in these cases, Lean uses an explicit parameter for the class's method.



# 演習問題
%%%
tag := "type-class-polymorphism-exercises"
%%%

## 偶数値リテラル
%%%
tag := none
%%%


Write an instance of {anchorName ofNatType}`OfNat` for the even number datatype from the {ref "even-numbers-ex"}[previous section's exercises] that uses recursive instance search.

## 再帰的なインスタンス探索の深さ
%%%
tag := none
%%%

Leanのコンパイラが再帰的なインスタンス探索を試みる回数には上限があります。これは前の練習問題で定義した偶数リテラルのサイズに制限を設けます。実験的にその制限を確認してみてください。
