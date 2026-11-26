# Functional Programming in Lean

<!--
*by David Thrane Christiansen*
-->

*著者：David Thrane Christiansen*

<!--
*Copyright Microsoft Corporation 2023*
-->

*著作権 Microsoft Corporation 2023*

<!--
This is a free book on using Lean 4 as a programming language. All code samples are tested with Lean 4 release `{{#lean_version}}`.
-->

本書は Lean 4 をプログラミング言語として使うための無料の書籍です。すべてのコード例は Lean 4 のリリース `{{#lean_version}}` でテストされています。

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

この最初のメンテナンスリリースでは、いくつかの細かな問題が修正され、本文が Lean の最新リリースに合わせて更新されました。

<!--
### May, 2023
-->

### 2023年5月

<!--
The book is now complete! Compared to the April pre-release, many small details have been improved and minor mistakes have been fixed.
-->

本書がついに完成しました！4月のプレリリースと比べて、多くの細かな点が改善され、軽微な誤りが修正されています。

<!--
### April, 2023
-->

### 2023年4月

<!--
This release adds an interlude on writing proofs with tactics as well as a final chapter that combines discussion of performance and cost models with proofs of termination and program equivalence.
This is the last release prior to the final release.
-->

このリリースでは、タクティクによる証明の書き方についての休憩の章（interlude）と、パフォーマンスとコストモデルについての議論を、停止性とプログラムの等価性の証明と組み合わせた最終章が追加されました。これは最終リリースの前の最後のリリースです。

<!--
### March, 2023
-->

### 2023年3月

<!--
This release adds a chapter on programming with dependent types and indexed families.
-->

このリリースでは、依存型と添字族を使ったプログラミングについての章が追加されました。

<!--
### January, 2023
-->

### 2023年1月

<!--
This release adds a chapter on monad transformers that includes a description of the imperative features that are available in `do`-notation.
-->

このリリースでは、モナド変換子についての章が追加されました。この章には、`do` 記法で利用できる命令型の機能の説明も含まれています。

<!--
### December, 2022
-->

### 2022年12月

<!--
This release adds a chapter on applicative functors that additionally describes structures and type classes in more detail.
This is accompanied with improvements to the description of monads.
The December 2022 release was delayed until January 2023 due to winter holidays.
-->

このリリースでは、アプリカティブ関手についての章が追加され、さらに構造体と型クラスについてもより詳しく説明されています。これに合わせて、モナドの説明も改善されました。2022年12月のリリースは、冬期休暇のため2023年1月まで遅れました。

<!--
### November, 2022
-->

### 2022年11月

<!--
This release adds a chapter on programming with monads. Additionally, the example of using JSON in the coercions section has been updated to include the complete code.
-->

このリリースでは、モナドを使ったプログラミングについての章が追加されました。さらに、型強制の節にある JSON を使った例が、完全なコードを含むように更新されました。

<!--
### October, 2022
-->

### 2022年10月

<!--
This release completes the chapter on type classes. In addition, a short interlude introducing propositions, proofs, and tactics has been added just before the chapter on type classes, because a small amount of familiarity with the concepts helps to understand some of the standard library type classes.
-->

このリリースでは、型クラスについての章が完成しました。加えて、型クラスの章の直前に、命題・証明・タクティクを紹介する短い休憩の章（interlude）が追加されました。これは、これらの概念に少し慣れておくと、標準ライブラリの型クラスのいくつかを理解しやすくなるためです。

<!--
### September, 2022
-->

### 2022年9月

<!--
This release adds the first half of a chapter on type classes, which are Lean's mechanism for overloading operators and an important means of organizing code and structuring libraries. Additionally, the second chapter has been updated to account for changes in Lean's stream API.
-->

このリリースでは、型クラスについての章の前半が追加されました。型クラスは、演算子をオーバーロードするための Lean の仕組みであり、コードの整理やライブラリの構造化のための重要な手段です。加えて、第2章が Lean のストリーム API の変更に合わせて更新されました。

<!--
### August, 2022
-->

### 2022年8月

<!--
This third public release adds a second chapter, which describes compiling and running programs along with Lean's model for side effects.
-->

この3回目の公開リリースでは、第2章が追加されました。この章では、プログラムのコンパイルと実行の方法に加えて、Lean における副作用のモデルについて説明しています。

<!--
### July, 2022
-->

### 2022年7月

<!--
The second public release completes the first chapter.
-->

2回目の公開リリースで、第1章が完成しました。

<!--
### June, 2022
-->

### 2022年6月

<!--
This was the first public release, consisting of an introduction and part of the first chapter.
-->

これが最初の公開リリースで、イントロダクションと第1章の一部で構成されていました。

<!--
## About the Author
-->

## 著者について

<!--
David Thrane Christiansen has been using functional languages for twenty years, and dependent types for ten.
Together with Daniel P. Friedman, he wrote [_The Little Typer_](https://thelittletyper.com/), an introduction to the key ideas of dependent type theory.
He has a Ph.D. from the IT University of Copenhagen.
During his studies, he was a major contributor to the first version of the Idris language.
Since leaving academia, he has worked as a software developer at Galois in Portland, Oregon and Deon Digital in Copenhagen, Denmark, and he was the Executive Director of the Haskell Foundation.
At the time of writing, he is employed at the [Lean Focused Research Organization](https://lean-fro.org) working full-time on Lean.
-->

David Thrane Christiansen は、関数型言語を20年、依存型を10年にわたって使用してきました。Daniel P. Friedman と共に、依存型理論の重要な考え方への入門書である [_The Little Typer_](https://thelittletyper.com/) を執筆しました。コペンハーゲン IT 大学で博士号を取得しています。在学中は、Idris 言語の最初のバージョンの主要な貢献者でした。学界を離れてからは、オレゴン州ポートランドの Galois とデンマークのコペンハーゲンの Deon Digital でソフトウェア開発者として働き、Haskell Foundation の Executive Director を務めました。執筆時点では、[Lean Focused Research Organization](https://lean-fro.org) に所属し、フルタイムで Lean の開発に取り組んでいます。

<!--
## License
-->

## ライセンス

<!--
<a rel="license" href="http://creativecommons.org/licenses/by/4.0/"><img alt="Creative Commons License" style="border-width:0" src="https://i.creativecommons.org/l/by/4.0/88x31.png" /></a><br />This work is licensed under a <a rel="license" href="http://creativecommons.org/licenses/by/4.0/">Creative Commons Attribution 4.0 International License</a>.
-->

<a rel="license" href="http://creativecommons.org/licenses/by/4.0/"><img alt="Creative Commons License" style="border-width:0" src="https://i.creativecommons.org/l/by/4.0/88x31.png" /></a><br />この作品は、<a rel="license" href="http://creativecommons.org/licenses/by/4.0/">クリエイティブ・コモンズ 表示 4.0 国際 ライセンス</a>の下に提供されています。
