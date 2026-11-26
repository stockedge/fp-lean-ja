module
public import VersoManual
import FPLean.Examples
import FPLean.FunctorApplicativeMonad.Inheritance
import FPLean.FunctorApplicativeMonad.Applicative
import FPLean.FunctorApplicativeMonad.ApplicativeContract
import FPLean.FunctorApplicativeMonad.Alternative
import FPLean.FunctorApplicativeMonad.Universes
import FPLean.FunctorApplicativeMonad.Complete
import FPLean.FunctorApplicativeMonad.Summary


open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.FunctorApplicativeMonad"

#doc (Manual) "関手・アプリカティブ関手・モナド" =>
%%%
file := "Functors___-Applicative-Functors___-and-Monads"
%%%

{anchorTerm FunctorPair}`Functor` と {moduleName}`Monad` はどちらもさらに型引数を待ち受ける型の演算を記述します。このことを理解するにあたって、{anchorTerm FunctorPair}`Functor` は変換対象のデータを保持するコンテナを記述し、{moduleName}`Monad` は副作用のあるプログラムのエンコードを記述するものと考えるのも1つの手でしょう。しかし、この理解は不完全です。というのも、 {moduleName}`Option` は {moduleName}`Functor` と {moduleName}`Monad` の両方のインスタンスを持ち、オプショナルな値と値の返却に失敗するかもしれない計算を_同時に_表現するからです。

データ構造の観点から、{anchorName AlternativeOption}`Option` はnullable型や高々1個の要素しか保持できないリストのようなものに少し似ています。制御構造の観点からは、{anchorName AlternativeOption}`Option` は結果を伴わずに早期リターンするかもしれない計算を表現します。通常、{anchorName FunctorValidate}`Functor` インスタンスを使うプログラムは {anchorName AlternativeOption}`Option` の使い道をデータ構造としてみなす場合が最も簡単であり、一方で {anchorName MonadExtends}`Monad` インスタンスを使うプログラムも {anchorName AlternativeOption}`Option` の使い道を早期の失敗を許可するものとみなす場合が最も簡単ですが、これらの観点両方を流暢に使えるようになることは関数型プログラミングの達人になるためには重要なポイントです。

関手とモナドの間には深い関係があります。実は_すべてのモナドは関手になります_。言い換えると、すべての関手がモナドにはならないため、モナドの抽象化は関手の抽象化よりも強力であるということです。さらに、両者の間には_アプリカティブ関手_（applicative functor）と呼ばれる抽象化が存在します。これもまた多くの興味深いプログラムを書くにあたって十分な力を持ち、{anchorName MonadExtends}`Monad` のインタフェースを使えないライブラリでも使うことができます。型クラス {anchorName ApplicativeValidate}`Applicative` はアプリカティブ関手のオーバーロードされた演算を提供します。すべてのモナドはアプリカティブ関手であり、またすべてのアプリカティブ関手は関手ですが、これらの逆は成り立ちません。

{include 1 FPLean.FunctorApplicativeMonad.Inheritance}

{include 1 FPLean.FunctorApplicativeMonad.Applicative}

{include 1 FPLean.FunctorApplicativeMonad.ApplicativeContract}

{include 1 FPLean.FunctorApplicativeMonad.Alternative}

{include 1 FPLean.FunctorApplicativeMonad.Universes}

{include 1 FPLean.FunctorApplicativeMonad.Complete}

{include 1 FPLean.FunctorApplicativeMonad.Summary}
