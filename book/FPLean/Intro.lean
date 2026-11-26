module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Intro"

#doc (Manual) "イントロダクション" =>
%%%
htmlSplit := .never
number := false
file := "Introduction"
%%%

Lean is an interactive theorem prover based on dependent type theory.
Originally developed at Microsoft Research, development now takes place at the [Lean FRO](https://lean-fro.org).
Dependent type theory unites the worlds of programs and proofs; thus, Lean is also a programming language.
Lean takes its dual nature seriously, and it is designed to be suitable for use as a general-purpose programming language—Lean is even implemented in itself.
This book is about writing programs in Lean.

プログラミング言語として見た場合、Lean は依存型を持つ正格（strict）な純粋関数型言語です。Lean でのプログラミングを学ぶには、これらの特徴がそれぞれプログラムの書き方に与える影響と、関数型プログラマのように考える方法を学ぶ必要があります。_正格性_（strictness）は、Lean における関数呼び出しが、ほとんどの言語と同様に機能することを意味します：つまり、関数本体の実行が始まる前に、引数が完全に計算されます。_純粋性_（purity）は、副作用を起こしうることがプログラムの型に明記されていない限り、Lean のプログラムがメモリ内で場所を変更したり、電子メールを送信したり、ファイルを削除したりといった副作用を起こしえないことを意味します。Lean は_関数型_言語であり、これは他の値と同様に関数が第一級の値であることと、プログラムの実行モデルが数式の評価から着想を得ていることを意味します。_依存型_（dependent types）は Lean の最も珍しい特徴であり、型すらも言語の第一級の部分にすることで、型がプログラムを含むことと、プログラムが型を計算することを可能にします。

本書は、Lean を学びたいが、必ずしも関数型言語を使ったことがないプログラマを対象としています。Haskell・OCaml・F# などの関数型言語に精通している必要はありません。一方、本書はループ・関数・データ構造など、ほとんどのプログラミング言語に共通する概念の知識を前提としています。本書は関数型プログラミングを学ぶ最初の一冊としては好適ですが、プログラミング全般を学ぶ最初の一冊としては不適切です。

Lean を証明支援系として使っている数学者は、いずれ自前の証明自動化ツールが必要になるでしょう。この本はそのような人たちのためのものでもあります。これらのツールは洗練されるにつれ関数型言語のプログラムに似てきますが、現役の数学者のほとんどは Python や Mathematica のような言語で訓練を受けています。本書は、より多くの数学者が保守可能で理解しやすい証明自動化ツールを書けるように、このような言語と関数型言語のギャップを埋める助けとなるでしょう。

本書は最初から最後まで直線的に、つまり飛ばさず読むことを意図しています。概念は1つずつ導入され、後の節は前の節を理解していることを前提としています。時には、先の章では簡単にしか触れなかったトピックについて、後の章で深く掘り下げることもあります。本書のいくつかの節には演習問題が含まれています。演習問題は、その節の理解を深めるために取り組む価値があります。また、本を読みながら Lean を実際に使い、学んだことを使う創造的な新しい方法を見つけることも有効です。

# Lean のインストール
%%%
tag := "getting-lean"
%%%

Lean でプログラムを書いて実行する前に、自分のコンピュータに Lean をセットアップする必要があります。Lean のツール構成は下記の通りです：

 * {lit}`elan` は、{lit}`rustup` や {lit}`ghcup` と同様に、Lean のツールチェーンを管理します。
 * {lit}`lake` は、{lit}`cargo`・{lit}`make`・Gradle と同様に、Lean パッケージとその依存関係をビルドします。
 * {lit}`lean`（シェルコマンド）は、個々の Lean ファイルを型検査し、コンパイルするだけでなく、編集中のファイルに関する情報をプログラマツールに提供します。通常、{lit}`lean` はユーザが直接呼び出すのではなく、他のツールによって呼び出されます。
 * Visual Studio Code や Emacs などのエディタ用のプラグイン（拡張機能）は、{lit}`lean` と情報交換し、その情報を便利な形で表示します。

Lean の最新のインストール方法については、[Lean Manual](https://lean-lang.org/lean4/doc/quickstart.html)を参照してください。

# 本書の書式
%%%
tag := "typographical-conventions"
%%%

Lean に_入力_（input）として提供されるコード例は、このような書式とします：

```anchor add1
def add1 (n : Nat) : Nat := n + 1
```

```anchorTerm add1_7
#eval add1 7
```

上の最後の行（{kw}`#eval` で始まる行）は、Lean に答えを計算するように指示するコマンドです。Lean の返事はこのような書式とします：

```anchorInfo add1_7
8
```

Lean が返すエラーメッセージはこのような書式とします：

```anchorError add1_string
Application type mismatch: The argument
  "seven"
has type
  String
but is expected to have type
  Nat
in the application
  add1 "seven"
```

警告はこのような書式とします：

```anchorWarning add1_warn
declaration uses `sorry`
```

# Unicode
%%%
tag := "unicode"
%%%


慣用的な Lean のコードには、ASCII には含まれないさまざまな Unicode 文字が使用されます。例えば、ギリシャ文字の {lit}`α` や {lit}`β`、矢印の {lit}`→` が、いずれも本書の第1章に登場します。Unicode 文字により、Lean のコードは通常の数学的表記により近くなります。

デフォルトの Lean の設定では、Visual Studio Code でも Emacs でも、バックスラッシュ（{lit}`\`）の後に名前を続けることで Unicode 文字を入力することができます。例えば、{lit}`α` と入力するには {lit}`\alpha` とタイプします。Visual Studio Code で文字の入力方法を調べるには、マウスでその文字をポイントしてツールチップを見ればよいです。Emacs の場合、問題の文字をポイントしてから {lit}`C-c C-k` を使えばよいです。



# リリース履歴
%%%
tag := "release-history"
number := false
htmlSplit := .never
%%%

## October, 2025
%%%
tag := none
%%%

The book has been updated to the latest stable Lean release (version 4.23.0), and now describes functional induction and the {tactic}`grind` tactic.

## August, 2025
%%%
tag := none
%%%

This is a maintenance release to resolve an issue with copy-pasting code from the book.

## July, 2025
%%%
tag := none
%%%

The book has been updated for version 4.21 of Lean.

## June, 2025
%%%
tag := none
%%%

The book has been reformatted with Verso.

## April, 2025
%%%
tag := none
%%%

The book has been extensively updated and now describes Lean version 4.18.

## January, 2024
%%%
tag := none
%%%

This is a minor bugfix release that fixes a regression in an example program.

## 2023年10月
%%%
tag := none
%%%

この最初のメンテナンスリリースでは、細かな問題をいくつか修正し、本文を Lean の最新リリースに合わせて更新しました。

## 2023年5月
%%%
tag := none
%%%

本書が完成しました！4月のプレリリースと比べて、多くの細部を改善し、細かな誤りを修正しました。

## 2023年4月
%%%
tag := none
%%%

このリリースでは、タクティクを使った証明の書き方に関する休憩を追加しました。また、性能とコストモデルの解説に、停止性とプログラム同値性の証明を組み合わせた最終章も加えました。これは最終リリース前の最後のリリースです。

## 2023年3月
%%%
tag := none
%%%

このリリースでは、依存型と添字付き族を使ったプログラミングの章を追加しました。

## 2023年1月
%%%
tag := none
%%%

このリリースでは、モナド変換子の章を追加しました。この章には、{kw}`do` 記法で利用可能な命令型機能の説明も含まれています。

## 2022年12月
%%%
tag := none
%%%

このリリースでは、アプリカティブ関手の章を追加しました。この章では、構造体と型クラスについてもより詳しく説明しています。あわせて、モナドの説明も改善しました。2022年12月のリリースは、冬期休暇のため2023年1月に延期されました。

## 2022年11月
%%%
tag := none
%%%
このリリースでは、モナドを使ったプログラミングの章を追加しました。また、型強制の節にある JSON の使用例を更新し、完全なコードを含めるようにしました。

## 2022年10月
%%%
tag := none
%%%
このリリースで、型クラスの章が完成しました。また、型クラスの章の直前に、命題・証明・タクティクを紹介する短い休憩を追加しました。これらの概念を少し知っておくと、標準ライブラリの型クラスの一部を理解しやすくなるためです。

## 2022年9月
%%%
tag := none
%%%
このリリースでは、型クラスに関する章の前半を追加しました。型クラスは演算子をオーバーロードするための Lean の仕組みであり、コードを整理してライブラリを構造化するための重要な手段です。また、第2章も Lean のストリーム API の変更に合わせて更新しました。

## 2022年8月
%%%
tag := none
%%%
3回目の一般公開となるこのリリースでは、第2章を追加しました。この章では、プログラムのコンパイルと実行、および Lean の副作用モデルについて解説しています。

## 2022年7月
%%%
tag := none
%%%
2回目の一般公開となるリリースで、第1章が完成しました。

## 2022年6月
%%%
tag := none
%%%
これが最初の一般公開リリースで、導入部と第1章の一部で構成されていました。


# 著者紹介
%%%
tag := "about-the-author"
%%%

David Thrane Christiansen has been using functional languages for twenty years, and dependent types for ten.
Together with Daniel P. Friedman, he wrote [_The Little Typer_](https://thelittletyper.com/), an introduction to the key ideas of dependent type theory.
He has a Ph.D. from the IT University of Copenhagen.
During his studies, he was a major contributor to the first version of the Idris language.
Since leaving academia, he has worked as a software developer at Galois in Portland, Oregon and Deon Digital in Copenhagen, Denmark, and he was the Executive Director of the Haskell Foundation.
At the time of writing, he is employed at the [Lean Focused Research Organization](https://lean-fro.org) working full-time on Lean.

# ライセンス
%%%
tag := "license"
%%%

{creativeCommons}

The original version of the book was written by David Thrane Christiansen on contract to Microsoft Corporation, who generously released it under a Creative Commons Attribution 4.0 International License.
The current version has been modified by the author from the original version to account for changes in newer versions of Lean.
A detailed account of the changes can be found in the book's [source code repository](https://github.com/leanprover/fp-lean/).
