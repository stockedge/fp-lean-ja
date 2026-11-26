module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

#doc (Manual) "次のステップ" =>
%%%
tag := "next-steps"
htmlSplit := .never
file := "Next-Steps"
%%%

本書は、ごくわずかの対話的定理証明を含めたLeanによる関数型プログラミングのごく基本的なことについて紹介しています。Leanのような依存型関数型言語の使用は深いトピックであり、語るべきことはまだまだあります。読者の興味に応じて、以下のリソースがLean4の学習に役立つでしょう。

# Lean自体の学習
%%%
tag := "learning-lean"
%%%

Lean4そのものについては以下のリソースで記述されています：

 * [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/) は、Lean を使って証明を書くためのチュートリアルです。
 * [The Lean 4 Manual](https://lean-lang.org/doc/reference/latest/) では、言語とその機能について詳しく解説しています。
 * [How To Prove It With Lean](https://djvelleman.github.io/HTPIwL/) は定評のある教科書 [_How To Prove It_](https://www.cambridge.org/highereducation/books/how-to-prove-it/6D2965D625C6836CD4A785A2C843B3DA) の Lean ベースの付録です。紙と鉛筆で数学的証明を書くための入門書です。
 * [Metaprogramming in Lean 4](https://github.com/arthurpaulino/lean4-metaprogramming-book) では、Lean の拡張メカニズムの概要を解説しています。中置演算子や記法から、マクロ・カスタムのタクティク・完全にカスタムな組み込み言語までを扱っています。
 * [Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/) は再帰に関するジョークが好きな読者には面白いかもしれません。

しかし、Leanを学び続ける最善の方法はコードを読み、実際に書いてみて、行き詰った時にはドキュメントを参照することです。さらに、[Lean Zulip](https://leanprover.zulipchat.com/) はほかのLeanユーザに会ったり、助けを求めたり、他の人を助けたりするのに最適な場所です。

# Leanによる数学
%%%
tag := none
%%%

[コミュニティサイト](https://leanprover-community.github.io/learn.html) では、数学者のための幅広い学習リソースが利用可能です。

# 計算機科学における依存型の利用
%%%
tag := none
%%%

Rocq は Lean と多くの共通点を持つ言語です。計算機科学者にとっては対話的な教科書 [Software Foundations](https://softwarefoundations.cis.upenn.edu/) シリーズは計算機科学における Rocq の応用について優れた入門書を提供しています。Lean と Rocq の基本的な考え方は非常に似ており、言語に対するスキルはシステム間で容易に移行可能です。

# 依存型によるプログラミング
%%%
tag := none
%%%

プログラムを構造化するために添字族と依存型を使うことを学びたいと思っているプログラマにとって、Edwin Bradyの [_Type Driven Development with Idris_](https://www.manning.com/books/type-driven-development-with-idris) は素晴らしい入門書となります。Rocq と同様、Idris は Lean の親戚ですが、タクティクはありません。

# 依存型の理解
%%%
tag := none
%%%

[_The Little Typer_](https://thelittletyper.com/) はプログラマのための本です。論理学やプログラミング言語の理論を正式に学んだことはないが、依存型理論の核となる考え方について理解を深めたい読者を対象としています。上記のすべてのリソースは、可能な限り実用的であることを目指しています。それに対し、_The Little Typer_はプログラミングの概念のみを用いて0から基本を構築する依存型理論へのアプローチを提示しています。免責事項：_Functional Programming in Lean_の著者は_The Little Typer_の著者でもあります。
