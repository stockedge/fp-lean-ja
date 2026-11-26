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
ここでは型引数 {anchorName HonestFunctor}`β` は明示的な引数であるため、{anchorName HonestFunctor}`mapConst` のデフォルトの定義ではこの引数に {anchorTerm HonestFunctor}`_` を与えます。これにより、プログラムの型チェックが通るような {anchorName HonestFunctor}`Function.const` に渡される一意な型を見つけるように Lean に指示します。{anchorTerm unfoldCompConst}`Function.comp map (Function.const _)` は {anchorTerm unfoldCompConst}`fun (x : α) (y : f β) => map (fun _ => x) y` と等価です。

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
{anchorName FunctorDatatype}`mk` の引数として渡される {lit}`map` メソッドの実装には {anchorTerm FunctorDatatype}`Type u` 上の2つの型を引数に取る関数を含みます。これは関数自体の型が {lit}`Type (u+1)` 上にあることを意味するため、{anchorName FunctorDatatype}`Functor` も少なくとも {anchorTerm FunctorDatatype}`u+1` のレベルでなければなりません。同様に、関数の他の引数は {anchorName FunctorDatatype}`f` を適用して作られた型を持つことから、それも少なくとも {anchorTerm FunctorDatatype}`v` のレベルでなければなりません。本節のすべての型クラスはこの性質を共有しています。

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

{ref "alternative"}[オルタナティブとバリデーションについての節] で紹介した {anchorName SeqRight}`seqRight` 関数は作用の観点から理解するのが最も簡単です。{anchorTerm seqRightSugar (module := Examples.FunctorApplicativeMonad)}`E1 *> E2` は脱糖すると {anchorTerm seqRightSugar (module := Examples.FunctorApplicativeMonad)}`SeqRight.seqRight E1 (fun () => E2)` となります。これは最初に {anchorName seqRightSugar (module:=Examples.FunctorApplicativeMonad)}`E1` 、次に {anchorName seqRightSugar (module:=Examples.FunctorApplicativeMonad)}`E2` を実行し、{anchorName seqRightSugar (module:=Examples.FunctorApplicativeMonad)}`E2` の結果のみを返却するものとして理解できます。{anchorName seqRightSugar (module:=Examples.FunctorApplicativeMonad)}`E1` から発生する作用によって {anchorName seqRightSugar (module:=Examples.FunctorApplicativeMonad)}`E2` が実行されなかったり、複数回実行されることがあり得ます。実際、{anchorName SeqRight}`f` が {anchorName Monad}`Monad` インスタンスを持つ場合、{anchorTerm seqRightSugar (module:=Examples.FunctorApplicativeMonad)}`E1 *> E2` は {lit}`do let _ ← E1; E2` と等価ですが、{anchorName SeqRight}`seqRight` は　{anchorName Validate (module:=Examples.FunctorApplicativeMonad)}`Validate` のようなモナドではない型でも使用できます。

これのいとこである {anchorName SeqLeft}`seqLeft` は一番左の式の値を返すという点を除けば非常に似ています。{anchorTerm seqLeftSugar}`E1 <* E2` は {anchorTerm seqLeftSugar}`SeqLeft.seqLeft E1 (fun () => E2)` に脱糖されます。{anchorTerm seqLeftType}`SeqLeft.seqLeft` は {anchorTerm seqLeftType}`f α → (Unit → f β) → f α` 型を持ち、これが {anchorTerm SeqLeft}`f α` を返すことを除けば {anchorName SeqRight}`seqRight` とそっくりです。{anchorTerm seqLeftSugar}`E1 <* E2` は最初に {anchorName seqLeftSugar}`E1` を、次に {anchorName seqLeftSugar}`E2` を実行し、最初の {anchorName seqLeftSugar}`E1` の結果を返すプログラムだと理解できます。もし {anchorName SeqLeft}`f` が {anchorName Monad}`Monad` インスタンスを持つ場合、{anchorTerm seqLeftSugar}`E1 <* E2` は {lit}`do let x ← E1; _ ← E2; pure x` と等価です。一般的に、{anchorName SeqLeft}`seqLeft` はバリデーションやパーサのような処理にて、値そのものを変化させずに値に対する追加の条件を指定するのに便利です。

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
{anchorTerm unfoldMapConstSeqLeft}`(fun x _ => x) <$> a` はどう解釈したらよいでしょうか？ここで、{anchorName unfoldMapConstSeqLeft}`a` は {anchorTerm unfoldMapConstSeqLeft}`f α` 型で、{anchorName unfoldMapConstSeqLeft}`f` は関手です。もし {anchorName unfoldMapConstSeqLeft}`f` が {anchorName extras}`List` の場合、{anchorTerm mapConstList}`(fun x _ => x) <$> [1, 2, 3]` は {anchorTerm mapConstList}`[fun _ => 1, fun _ => 2, fun _ => 3` に評価されます。もし {anchorName unfoldMapConstSeqLeft}`f` が {anchorName mapConstOption}`Option` の場合、{anchorTerm mapConstOption}`(fun x _ => x) <$> some "hello"` は {anchorTerm mapConstOption}`some (fun _ => "hello")` に評価されます。どちらの場合も、関手の中の値は引数を無視してもとの値を返す関数に置き換えられます。これを {anchorName Seq}`seq` と組み合わせると、この関数は {anchorName Seq}`seq` の第2引数を破棄します。

{anchorName SeqRight}`seqRight` のデフォルト実装は、{anchorName FunctionConstType}`Function.const` に追加の引数 {anchorName Applicative}`id` があることを除けば非常によく似ています。この定義も、最初に標準的な糖衣構文を導入し、次にいくつかの名前をその定義に置き換えることで同じように理解できます：
```anchorEvalSteps unfoldMapConstSeqRight
fun a b => Seq.seq (Functor.map (Function.const _ id) a) b
===>
fun a b => Seq.seq ((fun _ => id) <$> a) b
===>
fun a b => Seq.seq ((fun _ => fun x => x) <$> a) b
===>
fun a b => Seq.seq ((fun _ x => x) <$> a) b
```
{anchorTerm unfoldMapConstSeqRight}`(fun _ x => x) <$> a` はどう解釈したらよいでしょうか？ここでも例が役に立ちます。{anchorTerm mapConstIdList}`fun _ x => x) <$> [1, 2, 3]` は {anchorTerm mapConstIdList}`[fun x => x, fun x => x, fun x => x]` に評価され、{anchorTerm mapConstIdOption}`(fun _ x => x) <$> some "hello"` は {anchorTerm mapConstIdOption}`some (fun x => x)` に評価されます。言い換えると、{anchorTerm unfoldMapConstSeqRight}`(fun _ x => x) <$> a` は {anchorName unfoldMapConstSeqRight}`a` の全体的な形を保ちつつ、しかし各値を恒等関数に置き換えます。作用の観点からは、{anchorName unfoldMapConstSeqRight}`a` の副作用は発生しますが、{anchorName Seq}`seq` と一緒に使われることで、値が捨てられます。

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

 1. {anchorName mapConstOption}`Option` や {anchorName ApplicativeExcept (module:=Examples.FunctorApplicativeMonad)}`Except` などを例にして、{anchorName Monad}`Monad` の {anchorName HonestFunctor}`map` ・{anchorName Seq}`seq` ・{anchorName SeqLeft}`seqLeft` ・{anchorName SeqRight}`seqRight` のデフォルト実装を解釈してください。つまり、 {anchorName Bind}`bind` と {anchorName Pure}`pure` の定義をデフォルトの定義に置き換えて、{anchorName HonestFunctor}`map` ・{anchorName Seq}`seq` ・{anchorName SeqLeft}`seqLeft` ・{anchorName SeqRight}`seqRight` を手で書けるように単純化してください。
 2. {anchorName HonestFunctor}`map` と {anchorName Seq}`seq` のデフォルト実装が {anchorName Applicative}`Functor` と {anchorName Applicative}`Applicative` の約定を満たすことを手書き、もしくはテキストファイルで証明してください。この際には、通常の式の評価と同様に {anchorName Monad}`Monad` の約定のルールを使用しても構いません。
