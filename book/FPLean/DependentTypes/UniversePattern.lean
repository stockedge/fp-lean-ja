module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.DependentTypes.Finite"

#doc (Manual) "ユニバースによるデザインパターン" =>
%%%
tag := "universe-pattern"
file := "The-Universe-Design-Pattern"
%%%

Leanにおいて、{anchorTerm sundries}`Type` や {anchorTerm sundries}`Type 3` 、{anchorTerm sundries}`Prop` などの他の型を分類する型を宇宙（universe）と呼んでいます。しかし、_ユニバース_という用語は、Leanの型のサブセットを表すためのデータ型とデータ型のコンストラクタを実際の型に変換するための関数を使用するデザインパターンに対しても用いられます。このデータ型の値は、その型に対しての_コード_（code）と呼ばれます。

Just like Lean's built-in universes, the universes implemented with this pattern are types that describe some collection of available types, even though the mechanism by which it is done is different.
In Lean, there are types such as {anchorTerm sundries}`Type`, {anchorTerm sundries}`Type 3`, and {anchorTerm sundries}`Prop` that directly describe other types.
This arrangement is referred to as {deftech}_universes à la Russell_.
The user-defined universes described in this section represent all of their types as _data_, and include an explicit function to interpret these codes into actual honest-to-goodness types.
This arrangement is referred to as {deftech}_universes à la Tarski_.
While languages such as Lean that are based on dependent type theory almost always use Russell-style universes, Tarski-style universes are a useful pattern for defining APIs in these languages.

カスタムのユニバースを定義することで、APIで使用できる範囲に閉じた型のコレクションを切り出すことが可能になります。型のコレクションが閉じていることから、コードに対して再帰させることでユニバース内の_すべての_型に対してプログラムを動作させることができます。カスタムユニバースの一例として、以下ではコード {anchorName NatOrBool}`nat` は {anchorName NatOrBool}`Nat` を、{anchorName NatOrBool}`bool` は {anchorName NatOrBool}`Bool` をそれぞれ表しています：

```anchor NatOrBool
inductive NatOrBool where
  | nat | bool

abbrev NatOrBool.asType (code : NatOrBool) : Type :=
  match code with
  | .nat => Nat
  | .bool => Bool
```
{moduleName (module := Examples.DependentTypes)}`Vect` のコンストラクタのパターンマッチで期待される長さを絞り込めるように、コードのパターンマッチで型を絞り込むことができます。例えば、このユニバースの型を文字列からデシリアライズするプログラムは次のように書くことができます：

```anchor decode
def decode (t : NatOrBool) (input : String) : Option t.asType :=
  match t with
  | .nat => input.toNat?
  | .bool =>
    match input with
    | "true" => some true
    | "false" => some false
    | _ => none
```
{anchorName decode}`t` に対する依存パターンマッチにより、期待される結果の型 {anchorTerm decode}`t.asType` はそれぞれ {anchorTerm natOrBoolExamples}`NatOrBool.nat.asType` と {anchorTerm natOrBoolExamples}`NatOrBool.bool.asType` に精練され、これらは実際の型 {anchorName NatOrBool}`Nat` と {anchorName NatOrBool}`Bool` に計算されます。

他の一般的なデータと同じように、コードは再帰的である場合があります。{anchorName NestedPairs}`NestedPairs` 型は自然数型とあらゆる入れ子に対応したペアの型を実装しています：

```anchor NestedPairs
inductive NestedPairs where
  | nat : NestedPairs
  | pair : NestedPairs → NestedPairs → NestedPairs

abbrev NestedPairs.asType : NestedPairs → Type
  | .nat => Nat
  | .pair t1 t2 => asType t1 × asType t2
```
この場合、解釈関数 {anchorName NestedPairs}`NestedPairs.asType` は再帰的になります。これはユニバースに {anchorName NestedPairsbeq}`BEq` を実装するためには、コードに対する再帰が必要になるということです：

```anchor NestedPairsbeq
def NestedPairs.beq (t : NestedPairs) (x y : t.asType) : Bool :=
  match t with
  | .nat => x == y
  | .pair t1 t2 => beq t1 x.fst y.fst && beq t2 x.snd y.snd

instance {t : NestedPairs} : BEq t.asType where
  beq x y := t.beq x y
```

Even though every type in the {anchorName beqNoCases}`NestedPairs` universe already has a {anchorName beqNoCases}`BEq` instance, type class search does not automatically check every possible case of a datatype in an instance declaration, because there might be infinitely many such cases, as with {anchorName beqNoCases}`NestedPairs`.
Attempting to appeal directly to the {anchorName beqNoCases}`BEq` instances rather than explaining to Lean how to find them by recursion on the codes results in an error:
```anchor beqNoCases
instance {t : NestedPairs} : BEq t.asType where
  beq x y := x == y
```
```anchorError beqNoCases
failed to synthesize instance of type class
  BEq t.asType

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
エラーメッセージの {anchorName beqNoCases}`t` は {anchorName beqNoCases}`NestedPairs` 型の未知の値を表しています。

# 型クラス vs ユニバース
%%%
tag := "type-classes-vs-universe-pattern"
%%%

型クラスは必要なインタフェースの実装を持っている限りAPIとともにオープンエンドな型のコレクションを使用することができます。大体の場合、この方が望ましいです。APIのすべてのユースケースを事前に予測することは困難であり、型クラスはオリジナルの作者が予想したよりも多くの型でライブラリコードを使用できるようにする便利な方法です。

一方、Tarski風ユニバースは、APIがあらかじめ決められた型のコレクションでしか使えないように制限します。これはいくつかの状況で役に立ちます：
 * When a function should act very differently depending on which type it is passed—it is impossible to pattern match on types themselves, but pattern matching on codes for types is allowed
 * When an external system inherently limits the types of data that may be provided, and extra flexibility is not desired
 * When additional properties of a type are required over and above the implementation of some operations

型クラスはJavaやC#のインタフェースと同じような状況の多くで役に立ちます。一方で、Tarski風ユニバースはsealed classは使えそうだが、通常の帰納的データ型が使えないようなケースで役に立ちます。

# 有限の型に対するユニバース
%%%
tag := "finite-type-universe"
%%%

APIで使用できる型をあらかじめ決められたコレクションに制限することで、オープンエンドなAPIでは不可能な操作を可能にすることができます。例えば、関数は通常同値性を確かめることはできません。関数は同じ入力に対して同じ出力を写した時に等しいとみなせます。これは無限に時間がかかってしまう可能性があります。なぜなら、{anchorTerm sundries}`Nat → Bool` 型を持つ2つの関数を比較するにはすべての各 {anchorName sundries}`Nat` に対して関数が同じ {anchorName sundries}`Bool` を返すかどうかをチェックする必要があるからです。

言い換えれば、無限の型からの関数はそれ自体が無限です。関数は表として見ることができ、関数の引数の型が無限である場合はそれぞれのケースを表すために無限の行が必要になります。しかし有限の型からの関数はその表の行として有限個しか必要とせず、関数自体も有限となります。引数の型が有限である2つの関数は、すべての可能な引数を列挙し、それぞれの引数に対して関数を呼び出してその結果を比較することで関数同士が等しいかどうかをチェックすることができます。高階関数の同値チェックには与えられた型であるようなすべての関数を生成する必要があり、さらに引数の型の各要素を戻り値の各要素に写せるように戻り値の型が有限である必要があります。これは_速い_方法ではありませんが、有限時間で完了します。

有限の型を表現する1つの方法としてユニバースを使うものがあります：

```anchor Finite
inductive Finite where
  | unit : Finite
  | bool : Finite
  | pair : Finite → Finite → Finite
  | arr : Finite → Finite → Finite

abbrev Finite.asType : Finite → Type
  | .unit => Unit
  | .bool => Bool
  | .pair t1 t2 => asType t1 × asType t2
  | .arr dom cod => asType dom → asType cod
```
このユニバースでは関数型が矢印（{anchorName Finite}`arr`ow）で書かれることから、コンストラクタ {anchorName Finite}`arr` が関数型を表しています。

:::paragraph
Comparing two values from this universe for equality is almost the same as in the {anchorName NestedPairs}`NestedPairs` universe.
The only important difference is the addition of the case for {anchorName Finite}`arr`, which uses a helper called {anchorName FiniteAll}`Finite.enumerate` to generate every value from the type coded for by {anchorName FiniteBeq}`dom`, checking that the two functions return equal results for every possible input:

```anchor FiniteBeq
def Finite.beq (t : Finite) (x y : t.asType) : Bool :=
  match t with
  | .unit => true
  | .bool => x == y
  | .pair t1 t2 => beq t1 x.fst y.fst && beq t2 x.snd y.snd
  | .arr dom cod =>
    dom.enumerate.all fun arg => beq cod (x arg) (y arg)
```
標準ライブラリにある関数 {anchorName sundries}`List.all` は与えられた関数がリストのすべての要素で {anchorName sundries}`true` を返すかどうかをチェックします。この関数は真偽値の関数の同値性を確かめるために使用できます：
```anchor arrBoolBoolEq
#eval Finite.beq (.arr .bool .bool) (fun _ => true) (fun b => b == b)
```
```anchorInfo arrBoolBoolEq
true
```
また標準ライブラリの関数を比較するのにも使えます：
```anchor arrBoolBoolEq2
#eval Finite.beq (.arr .bool .bool) (fun _ => true) not
```
```anchorInfo arrBoolBoolEq2
false
```
関数合成などのツールを使って作られた関数でさえも比較することができます：
```anchor arrBoolBoolEq3
#eval Finite.beq (.arr .bool .bool) id (not ∘ not)
```
```anchorInfo arrBoolBoolEq3
true
```
これは {anchorName Finite}`Finite` ユニバースのコードがライブラリによって作成される特別に用意された類似物などではなく、Leanの_実際の_関数型を示すしているからです。
:::

{anchorName FiniteAll}`enumerate` の実装も {anchorName FiniteAll}`Finite` のコードに対する再帰です。
```anchor FiniteAll
  def Finite.enumerate (t : Finite) : List t.asType :=
    match t with
    | .unit => [()]
    | .bool => [true, false]
    | .pair t1 t2 => t1.enumerate.product t2.enumerate
    | .arr dom cod => dom.functions cod.enumerate
```
In the case for {anchorName Finite}`Unit`, there is only a single value.
In the case for {anchorName Finite}`Bool`, there are two values to return ({anchorName sundries}`true` and {anchorName sundries}`false`).
In the case for pairs, the result should be the Cartesian product of the values for the type coded for by {anchorName FiniteAll}`t1` and the values for the type coded for by {anchorName FiniteAll}`t2`.
In other words, every value from {anchorName FiniteAll}`dom` should be paired with every value from {anchorName FiniteAll}`cod`.
The helper function {anchorName ListProduct}`List.product` can certainly be written with an ordinary recursive function, but here it is defined using {kw}`for` in the identity monad:

```anchor ListProduct
def List.product (xs : List α) (ys : List β) : List (α × β) := Id.run do
  let mut out : List (α × β) := []
  for x in xs do
    for y in ys do
      out := (x, y) :: out
  pure out.reverse
```
最後に、関数に対する {anchorName FiniteAll}`Finite.enumerate` のケースは、対象のすべての戻り値のリストを引数として受け取る {anchorName FiniteFunctionSigStart}`Finite.functions` という補助関数に委譲されます。

Generally speaking, generating all of the functions from some finite type to a collection of result values can be thought of as generating the functions' tables.
Each function assigns an output to each input, which means that a given function has $`k` rows in its table when there are $`k` possible arguments.
Because each row of the table could select any of $`n` possible outputs, there are $`n ^ k` potential functions to generate.

繰り返しになりますが、有限の型から値へのリストへの関数の生成は、有限の型を記述するコードに対して再帰的に行われます：
```anchor FiniteFunctionSigStart
def Finite.functions
    (t : Finite)
    (results : List α) : List (t.asType → α) :=
  match t with
```

{anchorName Finite}`Unit` からの関数の表は1行です。これは関数がどの入力が与えられるかによって異なる結果を選ぶことができないからです。つまり、1つの入力に対して1つの関数が生成されます。
```anchor FiniteFunctionUnit
| .unit =>
  results.map fun r =>
    fun () => r
```
There are $`n^2` functions from {anchorName sundries}`Bool` when there are $`n` result values, because each individual function of type {anchorTerm sundries}`Bool → α` uses the {anchorName sundries}`Bool` to select between two particular {anchorName sundries}`α`s:
```anchor FiniteFunctionBool
| .bool =>
  (results.product results).map fun (r1, r2) =>
    fun
      | true => r1
      | false => r2
```
ペアからの関数を生成するにはカリー化を利用します。ペアからの関数はペアの最初の要素を受け取り、ペアの2番目の要素を待つ関数を返す関数に変換できます。こうすることで {anchorName FiniteFunctionSigStart}`Finite.functions` を再帰的に使うことができます：
```anchor FiniteFunctionPair
| .pair t1 t2 =>
  let f1s := t1.functions <| t2.functions results
  f1s.map fun f =>
    fun (x, y) =>
      f x y
```

高階関数の生成はちょっと頭を使います。各高階関数は関数を引数に取ります。この引数の関数はその入出力の挙動に基づいて他の関数と区別することができます。一般的に、高階関数は引数の関数をあらゆる引数に適用することができ、その適用結果に基づいてあらゆる挙動を実行することができます。このことから高階関数の構成手段が示唆されます：
 * Begin with a list of all possible arguments to the function that is itself an argument.
 * For each possible argument, construct all possible behaviors that can result from the observation of applying the argument function to the possible argument. This can be done using {anchorName FiniteFunctionSigStart}`Finite.functions` and recursion over the rest of the possible arguments, because the result of the recursion represents the functions based on the observations of the rest of the possible arguments. {anchorName FiniteFunctionSigStart}`Finite.functions` constructs all the ways of achieving these based on the observation for the current argument.
 * For potential behavior in response to these observations, construct a higher-order function that applies the argument function to the current possible argument. The result of this is then passed to the observation behavior.
 * The base case of the recursion is a higher-order function that observes nothing for each result value—it ignores the argument function and simply returns the result value.

この再帰関数を直接定義しようとすると、Leanは関数全体が終了することを証明できません。しかし、_右畳み込み_（right fold）と呼ばれるより単純な再帰の形式を使用することで、関数が終了することを終了チェッカに明確に伝えることができます。右畳み込みは3つの引数を受け取ります：すなわち、リストの先頭と末尾の再帰結果を結合するステップ関数、リストが空の時に返すデフォルト値、そして処理対象のリストです。この処理は本質的にはリストを解析し、リストの各 {lit}`::` をステップ関数の呼び出しに置き換え、 {lit}`[]` をデフォルト値に置き換えます：

```anchor foldr
def List.foldr (f : α → β → β) (default : β) : List α → β
  | []     => default
  | a :: l => f a (foldr f default l)
```
リストの {anchorName sundries}`Nat` の合計を求めるには {anchorName foldrSum}`foldr` を使用します：
```anchorEvalSteps foldrSum
[1, 2, 3, 4, 5].foldr (· + ·) 0
===>
(1 :: 2 :: 3 :: 4 :: 5 :: []).foldr (· + ·) 0
===>
(1 + 2 + 3 + 4 + 5 + 0)
===>
15
```

{anchorName foldrSum}`foldr` を使うことで、高階関数は次のように作ることができます：
```anchor FiniteFunctionArr
    | .arr t1 t2 =>
      let args := t1.enumerate
      let base :=
        results.map fun r =>
          fun _ => r
      args.foldr
        (fun arg rest =>
          (t2.functions rest).map fun more =>
            fun f => more (f arg) f)
        base
```
The complete definition of {anchorName FiniteFunctions}`Finite.functions` is:
```anchor FiniteFunctions
def Finite.functions
    (t : Finite)
    (results : List α) : List (t.asType → α) :=
  match t with
| .unit =>
  results.map fun r =>
    fun () => r
| .bool =>
  (results.product results).map fun (r1, r2) =>
    fun
      | true => r1
      | false => r2
| .pair t1 t2 =>
  let f1s := t1.functions <| t2.functions results
  f1s.map fun f =>
    fun (x, y) =>
      f x y
    | .arr t1 t2 =>
      let args := t1.enumerate
      let base :=
        results.map fun r =>
          fun _ => r
      args.foldr
        (fun arg rest =>
          (t2.functions rest).map fun more =>
            fun f => more (f arg) f)
        base
```



{anchorName MutualStart}`Finite.enumerate` と {anchorName FiniteFunctions}`Finite.functions` がお互いに呼び合っているため、これらは {kw}`mutual` ブロック内で定義しなければなりません。つまり、{anchorName MutualStart}`Finite.enumerate` の定義の直前に {kw}`mutual` キーワードが置かれます：
```anchor MutualStart
mutual
  def Finite.enumerate (t : Finite) : List t.asType :=
    match t with
```
そして {anchorName FiniteFunctions}`Finite.functions` の定義の直後に {kw}`end` キーワードが置かれます：
```anchor MutualEnd
    | .arr t1 t2 =>
      let args := t1.enumerate
      let base :=
        results.map fun r =>
          fun _ => r
      args.foldr
        (fun arg rest =>
          (t2.functions rest).map fun more =>
            fun f => more (f arg) f)
        base
end
```

This algorithm for comparing functions is not particularly practical.
The number of cases to check grows exponentially; even a simple type like {anchorTerm lots}`((Bool × Bool) → Bool) → Bool` describes {anchorInfoText nestedFunLength}`65536` distinct functions.
Why are there so many?
Based on the reasoning above, and using $`\left| T \right|` to represent the number of values described by the type $`T`, we should expect that
$$`\left| \left( \left( \mathtt{Bool} \times \mathtt{Bool} \right) \rightarrow \mathtt{Bool} \right) \rightarrow \mathtt{Bool} \right|`
is
$$`\left|\mathrm{Bool}\right|^{\left| \left( \mathtt{Bool} \times \mathtt{Bool} \right) \rightarrow \mathtt{Bool} \right| },`
which is
$$`2^{2^{\left| \mathtt{Bool} \times \mathtt{Bool} \right| }},`
which is
$$`2^{2^4}`
or 65536.
Nested exponentials grow quickly, and there are many higher-order functions.


# 演習問題
%%%
tag := "universe-exercises"
%%%

 * Write a function that converts any value from a type coded for by {anchorName Finite}`Finite` into a string. Functions should be represented as their tables.
 * Add the empty type {anchorName sundries}`Empty` to {anchorName Finite}`Finite` and {anchorName FiniteBeq}`Finite.beq`.
 * Add {anchorName sundries}`Option` to {anchorName Finite}`Finite` and {anchorName FiniteBeq}`Finite.beq`.
