module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.FunctorApplicativeMonad.ActualDefs"

#doc (Manual) "完全な定義" =>
%%%
tag := "complete-definitions"
file := "The-Complete-Definitions"
%%%

ようやく関連する言語機能をすべて紹介したので、本節ではLeanの標準ライブラリにある {anchorName HonestFunctor}`Functor` と {anchorName Applicative}`Applicative` 、{anchorName Monad}`Monad` の正真正銘完全な定義について説明します。理解促進のために細部に至るまで省略しません。

# 関手
%%%
tag := "complete-functor-definition"
%%%


{anchorName Applicative}`Functor` クラスの完全な定義では、宇宙多相とデフォルトメソッドの実装が用いられています：

```anchor HonestFunctor
class Functor (f : Type u → Type v) : Type (max (u+1) v) where
  map : {α β : Type u} → (α → β) → f α → f β
  mapConst : {α β : Type u} → α → f β → f α :=
    Function.comp map (Function.const _)
```
この定義において、{anchorName HonestFunctor}`Function.comp` は関数合成のことで、よく {lit}`∘` という演算子として記述されます。{anchorName HonestFunctor}`Function.const` は_定数関数_（constant function）で、引数を2つ取り、2つ目を無視する関数です。この関数に1つだけ引数を適用することで常に同じ値を返す関数が出来上がります。これは関数を要求するAPIに対して、プログラムとしては引数ごとに異なる計算結果を返す必要がない場合に有用です。{anchorName HonestFunctor}`Function.const` の定義を簡潔にすると以下のようになります：

```anchor simpleConst
def simpleConst  (x : α) (_ : β) : α := x
```
この関数に1つ引数を適用した上で {anchorTerm extras}`List.map` の関数の引数として使うとその便利さがよくわかるでしょう：
```anchor mapConst
#eval [1, 2, 3].map (simpleConst "same")
```
```anchorInfo mapConst
["same", "same", "same"]
```
この関数は実際には以下のシグネチャを持ちます：
```anchorInfo FunctionConstType
Function.const.{u, v} {α : Sort u} (β : Sort v) (a : α) : β → α
```
Here, the type argument {anchorName HonestFunctor}`β` is an explicit argument, so the default definition of {anchorName HonestFunctor}`mapConst` provides an {anchorTerm HonestFunctor}`_` argument that instructs Lean to find a unique type to pass to {anchorName HonestFunctor}`Function.const` that would cause the program to type check.
{anchorTerm unfoldCompConst}`Function.comp map (Function.const _)` is equivalent to {anchorTerm unfoldCompConst}`fun (x : α) (y : f β) => map (fun _ => x) y`.

{anchorName HonestFunctor}`Functor` クラスは {anchorTerm HonestFunctor}`u+1` と {anchorTerm HonestFunctor}`v` のうち大きい方の宇宙に存在します。ここで、 {anchorTerm HonestFunctor}`u` は {anchorName HonestFunctor}`f` の引数として受け入れられる宇宙レベルで、{anchorTerm HonestFunctor}`v` は {anchorName HonestFunctor}`f` が返す宇宙です。{anchorName HonestFunctor}`Functor` 型クラスを実装する構造体が何故 {anchorTerm HonestFunctor}`u` よりも大きな宇宙に存在しなければならないかということを説明するために、まず簡略化したクラス定義から始めます：

```anchor FunctorSimplified
class Functor (f : Type u → Type v) : Type (max (u+1) v) where
  map : {α β : Type u} → (α → β) → f α → f β
```
この型クラスの構造体型は以下の帰納型と等価です：

```anchor FunctorDatatype
inductive Functor (f : Type u → Type v) : Type (max (u+1) v) where
  | mk : ({α β : Type u} → (α → β) → f α → f β) → Functor f
```
The implementation of the {lit}`map` method that is passed as an argument to {anchorName FunctorDatatype}`mk` contains a function that takes two types in {anchorTerm FunctorDatatype}`Type u` as arguments.
This means that the type of the function itself is in {lit}`Type (u+1)`, so {anchorName FunctorDatatype}`Functor` must also be at a level that is at least {anchorTerm FunctorDatatype}`u+1`.
Similarly, other arguments to the function have a type built by applying {anchorName FunctorDatatype}`f`, so it must also have a level that is at least {anchorTerm FunctorDatatype}`v`.
All the type classes in this section share this property.

# アプリカティブ関手
%%%
tag := "complete-applicative-definition"
%%%

{anchorName Applicative}`Applicative` 型クラスは実際にはいくつかの小さなクラスから構成されており、それぞれに関連するメソッドが含まれています。最初は {anchorName Applicative}`Pure` と {anchorName Applicative}`Seq` で、それぞれ {anchorName Applicative}`pure` と {anchorName Seq}`seq` を含んでいます：

```anchor Pure
class Pure (f : Type u → Type v) : Type (max (u+1) v) where
  pure {α : Type u} : α → f α
```

```anchor Seq
class Seq (f : Type u → Type v) : Type (max (u+1) v) where
  seq : {α β : Type u} → f (α → β) → (Unit → f α) → f β
```

これらに加えて、{anchorName Applicative}`Applicative` は　{anchorName SeqRight}`SeqRight` とこれに似た {anchorName SeqLeft}`SeqLeft` クラスにも依存しています：

```anchor SeqRight
class SeqRight (f : Type u → Type v) : Type (max (u+1) v) where
  seqRight : {α β : Type u} → f α → (Unit → f β) → f β
```

```anchor SeqLeft
class SeqLeft (f : Type u → Type v) : Type (max (u+1) v) where
  seqLeft : {α β : Type u} → f α → (Unit → f β) → f α
```

The {anchorName SeqRight}`seqRight` function, which was introduced in the {ref "alternative"}[section about alternatives and validation], is easiest to understand from the perspective of effects.
{anchorTerm seqRightSugar (module := Examples.FunctorApplicativeMonad)}`E1 *> E2`, which desugars to {anchorTerm seqRightSugar (module := Examples.FunctorApplicativeMonad)}`SeqRight.seqRight E1 (fun () => E2)`, can be understood as first executing {anchorName seqRightSugar (module:=Examples.FunctorApplicativeMonad)}`E1`, and then {anchorName seqRightSugar (module:=Examples.FunctorApplicativeMonad)}`E2`, resulting only in {anchorName seqRightSugar (module:=Examples.FunctorApplicativeMonad)}`E2`'s result.
Effects from {anchorName seqRightSugar (module:=Examples.FunctorApplicativeMonad)}`E1` may result in {anchorName seqRightSugar (module:=Examples.FunctorApplicativeMonad)}`E2` not being run, or being run multiple times.
Indeed, if {anchorName SeqRight}`f` has a {anchorName Monad}`Monad` instance, then {anchorTerm seqRightSugar (module:=Examples.FunctorApplicativeMonad)}`E1 *> E2` is equivalent to {lit}`do let _ ← E1; E2`, but {anchorName SeqRight}`seqRight` can be used with types like {anchorName Validate (module:=Examples.FunctorApplicativeMonad)}`Validate` that are not monads.

Its cousin {anchorName SeqLeft}`seqLeft` is very similar, except the leftmost expression's value is returned.
{anchorTerm seqLeftSugar}`E1 <* E2` desugars to {anchorTerm seqLeftSugar}`SeqLeft.seqLeft E1 (fun () => E2)`.
{anchorTerm seqLeftType}`SeqLeft.seqLeft` has type {anchorTerm seqLeftType}`f α → (Unit → f β) → f α`, which is identical to that of {anchorName SeqRight}`seqRight` except for the fact that it returns {anchorTerm SeqLeft}`f α`.
{anchorTerm seqLeftSugar}`E1 <* E2` can be understood as a program that first executes {anchorName seqLeftSugar}`E1`, and then {anchorName seqLeftSugar}`E2`, returning the original result for {anchorName seqLeftSugar}`E1`.
If {anchorName SeqLeft}`f` has a {anchorName Monad}`Monad` instance, then {anchorTerm seqLeftSugar}`E1 <* E2` is equivalent to {lit}`do let x ← E1; _ ← E2; pure x`.
Generally speaking, {anchorName SeqLeft}`seqLeft` is useful for specifying extra conditions on a value in a validation or parser-like workflow without changing the value itself.

{anchorName Applicative}`Applicative` の定義は {anchorName Applicative}`Functor` に加えてこれらすべてのクラスを継承しています：

```anchor Applicative
class Applicative (f : Type u → Type v)
    extends Functor f, Pure f, Seq f, SeqLeft f, SeqRight f where
  map      := fun x y => Seq.seq (pure x) fun _ => y
  seqLeft  := fun a b => Seq.seq (Functor.map (Function.const _) a) b
  seqRight := fun a b => Seq.seq (Functor.map (Function.const _ id) a) b
```
{anchorName Applicative}`Applicative` の完全な定義には {anchorName Applicative}`pure` と {anchorName Seq}`seq` の定義だけが必要です。というのも {anchorName Applicative}`Functor` ・{anchorName SeqLeft}`SeqLeft` ・{anchorName SeqRight}`SeqRight` のすべてのメソッドにデフォルトの定義があるからです。{anchorName HonestFunctor}`Functor` の {anchorName HonestFunctor}`mapConst` メソッドには {anchorName Applicative}`Functor.map` によるデフォルトの実装があります。これらのデフォルト実装をオーバーライドして良いのは、挙動が同じなのにより効率的な新しい関数がある場合のみとすべきです。デフォルト実装はその実装について、自動生成コードと同じ正しさを持つことへの仕様とみなすべきでしょう。

{anchorName SeqLeft}`seqLeft` のデフォルト実装はとてもコンパクトです。いくつかの名前を糖衣構文や定義に置き換えると、別の視点が見えてきます。以下のデフォルト実装：
```anchorTerm unfoldMapConstSeqLeft
Seq.seq (Functor.map (Function.const _) a) b
```
は以下になります：
```anchorTerm unfoldMapConstSeqLeft
fun a b => Seq.seq ((fun x _ => x) <$> a) b
```
How should {anchorTerm unfoldMapConstSeqLeft}`(fun x _ => x) <$> a` be understood?
Here, {anchorName unfoldMapConstSeqLeft}`a` has type {anchorTerm unfoldMapConstSeqLeft}`f α`, and {anchorName unfoldMapConstSeqLeft}`f` is a functor.
If {anchorName unfoldMapConstSeqLeft}`f` is {anchorName extras}`List`, then {anchorTerm mapConstList}`(fun x _ => x) <$> [1, 2, 3]` evaluates to {anchorTerm mapConstList}`[fun _ => 1, fun _ => 2, fun _ => 3`.
If {anchorName unfoldMapConstSeqLeft}`f` is {anchorName mapConstOption}`Option`, then {anchorTerm mapConstOption}`(fun x _ => x) <$> some "hello"` evaluates to {anchorTerm mapConstOption}`some (fun _ => "hello")`.
In each case, the values in the functor are replaced by functions that return the original value, ignoring their argument.
When combined with {anchorName Seq}`seq`, this function discards the values from {anchorName Seq}`seq`'s second argument.

The default implementation for {anchorName SeqRight}`seqRight` is very similar, except {anchorName FunctionConstType}`Function.const` has an additional argument {anchorName Applicative}`id`.
This definition can be understood similarly, by first introducing some standard syntactic sugar and then replacing some names with their definitions:
```anchorEvalSteps unfoldMapConstSeqRight
fun a b => Seq.seq (Functor.map (Function.const _ id) a) b
===>
fun a b => Seq.seq ((fun _ => id) <$> a) b
===>
fun a b => Seq.seq ((fun _ => fun x => x) <$> a) b
===>
fun a b => Seq.seq ((fun _ x => x) <$> a) b
```
How should {anchorTerm unfoldMapConstSeqRight}`(fun _ x => x) <$> a` be understood?
Once again, examples are useful.
{anchorTerm mapConstIdList}`fun _ x => x) <$> [1, 2, 3]` is equivalent to {anchorTerm mapConstIdList}`[fun x => x, fun x => x, fun x => x]`, and {anchorTerm mapConstIdOption}`(fun _ x => x) <$> some "hello"` is equivalent to {anchorTerm mapConstIdOption}`some (fun x => x)`.
In other words, {anchorTerm unfoldMapConstSeqRight}`(fun _ x => x) <$> a` preserves the overall shape of {anchorName unfoldMapConstSeqRight}`a`, but each value is replaced by the identity function.
From the perspective of effects, the side effects of {anchorName unfoldMapConstSeqRight}`a` occur, but the values are thrown out when it is used with {anchorName Seq}`seq`.

# モナド
%%%
tag := "complete-monad-definition"
%%%

{anchorName Applicative}`Applicative` を構成する操作がそれぞれの型クラスに分かれているように、{anchorName Bind}`Bind` も独自のクラスを持ちます：

```anchor Bind
class Bind (m : Type u → Type v) where
  bind : {α β : Type u} → m α → (α → m β) → m β
```
{anchorName Monad}`Monad` は {anchorName Bind}`Bind` と共に {anchorName Applicative}`Applicative` を継承しています：

```anchor Monad
class Monad (m : Type u → Type v) : Type (max (u+1) v)
    extends Applicative m, Bind m where
  map      f x := bind x (Function.comp pure f)
  seq      f x := bind f fun y => Functor.map y (x ())
  seqLeft  x y := bind x fun a => bind (y ()) (fun _ => pure a)
  seqRight x y := bind x fun _ => y ()
```
クラスの階層全体から継承したメソッドとデフォルトのメソッドを走査すると、{anchorName Monad}`Monad` インスタンスに必要な実装は {anchorName Bind}`bind` と {anchorName Pure}`pure` だけであることがわかります。つまり、{anchorName Monad}`Monad` インスタンスは自動的に {anchorName Seq}`seq` ・{anchorName SeqLeft}`seqLeft` ・{anchorName SeqRight}`seqRight` ・{anchorName HonestFunctor}`map` ・{anchorName HonestFunctor}`mapConst` の実装を生成します。APIの教会から見ると、{anchorName Monad}`Monad` インスタンスを持つ型は {anchorName Bind}`Bind` ・{anchorName Pure}`Pure` ・{anchorName Seq}`Seq` ・{anchorName Applicative}`Functor` ・{anchorName SeqLeft}`SeqLeft` ・{anchorName SeqRight}`SeqRight` のインスタンスを持つことになります。


# 演習問題
%%%
tag := "complete-functor-applicative-monad-exercises"
%%%

 1. Understand the default implementations of {anchorName HonestFunctor}`map`, {anchorName Seq}`seq`, {anchorName SeqLeft}`seqLeft`, and {anchorName SeqRight}`seqRight` in {anchorName Monad}`Monad` by working through examples such as {anchorName mapConstOption}`Option` and {anchorName ApplicativeExcept (module:=Examples.FunctorApplicativeMonad)}`Except`. In other words, substitute their definitions for {anchorName Bind}`bind` and {anchorName Pure}`pure` into the default definitions, and simplify them to recover the versions {anchorName HonestFunctor}`map`, {anchorName Seq}`seq`, {anchorName SeqLeft}`seqLeft`, and {anchorName SeqRight}`seqRight` that would be written by hand.
 2. On paper or in a text file, prove to yourself that the default implementations of {anchorName HonestFunctor}`map` and {anchorName Seq}`seq` satisfy the contracts for {anchorName Applicative}`Functor` and {anchorName Applicative}`Applicative`. In this argument, you're allowed to use the rules from the {anchorName Monad}`Monad` contract as well as ordinary expression evaluation.
