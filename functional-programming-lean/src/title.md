# Functional Programming in Lean

<!--
*by David Thrane Christiansen*
-->

*David Thrane Christiansen 著*

*Copyright Microsoft Corporation 2023*

<!--
This is a free book on using Lean 4 as a programming language. All code samples are tested with Lean 4 release `{{#lean_version}}`.
-->

本書は、Lean 4 をプログラミング言語として使うための無料の書籍です。すべてのコード例は、Lean 4 のリリース `{{#lean_version}}` でテストされています。

<!--
## Release history
-->

## リリース履歴

<!--
### October, 2023
-->

### 2023年10月

<!--
In this first maintenance release, a number of smaller issues were fixed and the text was brought up to date with the latest release of Lean.
-->

この最初のメンテナンスリリースでは、細かな問題をいくつか修正し、本文を Lean の最新リリースに合わせて更新しました。

<!--
### May, 2023
-->

### 2023年5月

<!--
The book is now complete! Compared to the April pre-release, many small details have been improved and minor mistakes have been fixed.
-->

本書が完成しました！4月のプレリリースと比べて、多くの細部を改善し、細かな誤りを修正しました。

<!--
### April, 2023
-->

### 2023年4月

<!--
This release adds an interlude on writing proofs with tactics as well as a final chapter that combines discussion of performance and cost models with proofs of termination and program equivalence.
This is the last release prior to the final release.
-->

このリリースでは、タクティクを使った証明の書き方に関する休憩を追加しました。また、性能とコストモデルの解説に、停止性とプログラム同値性の証明を組み合わせた最終章も加えました。これは最終リリース前の最後のリリースです。

<!--
### March, 2023
-->

### 2023年3月

<!--
This release adds a chapter on programming with dependent types and indexed families.
-->

このリリースでは、依存型と添字付き族を使ったプログラミングの章を追加しました。

<!--
### January, 2023
-->

### 2023年1月

<!--
This release adds a chapter on monad transformers that includes a description of the imperative features that are available in `do`-notation.
-->

このリリースでは、モナド変換子の章を追加しました。この章には、`do` 記法で利用可能な命令型機能の説明も含まれています。

<!--
### December, 2022
-->

### 2022年12月

<!--
This release adds a chapter on applicative functors that additionally describes structures and type classes in more detail.
This is accompanied with improvements to the description of monads.
The December 2022 release was delayed until January 2023 due to winter holidays.
-->

このリリースでは、アプリカティブ関手の章を追加しました。この章では、構造体と型クラスについてもより詳しく説明しています。あわせて、モナドの説明も改善しました。2022年12月のリリースは、冬期休暇のため2023年1月に延期されました。

<!--
### November, 2022
-->

### 2022年11月

<!--
This release adds a chapter on programming with monads. Additionally, the example of using JSON in the coercions section has been updated to include the complete code.
-->

このリリースでは、モナドを使ったプログラミングの章を追加しました。また、型強制の節にある JSON の使用例を更新し、完全なコードを含めるようにしました。

<!--
### October, 2022
-->

### 2022年10月

<!--
This release completes the chapter on type classes. In addition, a short interlude introducing propositions, proofs, and tactics has been added just before the chapter on type classes, because a small amount of familiarity with the concepts helps to understand some of the standard library type classes.
-->

このリリースで、型クラスの章が完成しました。また、型クラスの章の直前に、命題・証明・タクティクを紹介する短い休憩を追加しました。これらの概念を少し知っておくと、標準ライブラリの型クラスの一部を理解しやすくなるためです。

<!--
### September, 2022
-->

### 2022年9月

<!--
This release adds the first half of a chapter on type classes, which are Lean's mechanism for overloading operators and an important means of organizing code and structuring libraries. Additionally, the second chapter has been updated to account for changes in Lean's stream API.
-->

このリリースでは、型クラスに関する章の前半を追加しました。型クラスは演算子をオーバーロードするための Lean の仕組みであり、コードを整理してライブラリを構造化するための重要な手段です。また、第2章も Lean のストリーム API の変更に合わせて更新しました。

<!--
### August, 2022
-->

### 2022年8月

<!--
This third public release adds a second chapter, which describes compiling and running programs along with Lean's model for side effects.
-->

3回目の一般公開となるこのリリースでは、第2章を追加しました。この章では、プログラムのコンパイルと実行、および Lean の副作用モデルについて解説しています。

<!--
### July, 2022
-->

### 2022年7月

<!--
The second public release completes the first chapter.
-->

2回目の一般公開となるリリースで、第1章が完成しました。

<!--
### June, 2022
-->

### 2022年6月

<!--
This was the first public release, consisting of an introduction and part of the first chapter.
-->

これが最初の一般公開リリースで、導入部と第1章の一部で構成されていました。

<!--
## About the Author
-->

## 著者紹介

<!--
David Thrane Christiansen has been using functional languages for twenty years, and dependent types for ten.
Together with Daniel P. Friedman, he wrote [_The Little Typer_](https://thelittletyper.com/), an introduction to the key ideas of dependent type theory.
He has a Ph.D. from the IT University of Copenhagen.
During his studies, he was a major contributor to the first version of the Idris language.
Since leaving academia, he has worked as a software developer at Galois in Portland, Oregon and Deon Digital in Copenhagen, Denmark, and he was the Executive Director of the Haskell Foundation.
At the time of writing, he is employed at the [Lean Focused Research Organization](https://lean-fro.org) working full-time on Lean.
-->

David Thrane Christiansen は、関数型言語を20年間、依存型を10年間使い続けています。Daniel P. Friedman との共著で、依存型理論の重要な考え方を解説する入門書[『The Little Typer』](https://thelittletyper.com/)を執筆しました。コペンハーゲン IT 大学で博士号を取得しています。在学中は、Idris 言語の初期バージョンに大きく貢献しました。学界を離れた後は、オレゴン州ポートランドの Galois やデンマーク・コペンハーゲンの Deon Digital でソフトウェア開発者として働き、Haskell Foundation の事務局長も務めました。本書の執筆時点では、[Lean Focused Research Organization](https://lean-fro.org) に所属し、フルタイムで Lean に取り組んでいます。

<!--
## License
-->

## ライセンス

<!--
<a rel="license" href="http://creativecommons.org/licenses/by/4.0/"><img alt="Creative Commons License" style="border-width:0" src="https://i.creativecommons.org/l/by/4.0/88x31.png" /></a><br />This work is licensed under a <a rel="license" href="http://creativecommons.org/licenses/by/4.0/">Creative Commons Attribution 4.0 International License</a>.
-->

<a rel="license" href="http://creativecommons.org/licenses/by/4.0/"><img alt="Creative Commons License" style="border-width:0" src="https://i.creativecommons.org/l/by/4.0/88x31.png" /></a><br />この作品は、<a rel="license" href="http://creativecommons.org/licenses/by/4.0/">クリエイティブ・コモンズ 表示4.0国際ライセンス</a>の下に提供されています。
