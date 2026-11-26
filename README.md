# Functional Programming in Lean

This repository contains the source code of the book Functional Programming in Lean by David Thrane Christiansen.

The original version of the book was released by Microsoft Corporation in 2023 under a Creative Commons Attribution 4.0 International License. The current version has been modified by the author from the original version to account for changes in newer versions of Lean and to use Verso; these changes are copyright 2023-2025 Lean FRO, LLC. A detailed account of the changes can be found in the book's [source code repository](https://github.com/leanprover/fp-lean/).

Generally speaking, the code in this repository is not intended to work on all computers. The purpose of the repository is to produce the book's HTML for readers. In particular, it probably only works on Unix-like systems, due to the way that the built-in tests exercise the programs built in the book. Building the book requires at least a C compiler available as `cc`, with the POSIX headers, and a Unix-like shell.

To build the book, change to the [`book`](book/) directory and run `lake exe fp-lean`. After this, `book/_out/html-multi` contains a multi-page Web version of the book.

To read the book locally, serve that directory over HTTP and open the address that the server prints:

```
lake exe verso-serve
```

## Publishing

The book is published by pushing a tag whose name starts with `release-`. CI builds the tagged commit and deploys it to the production site. Publication happens on `release-` tags alone.

Every other build gets a preview deploy instead: pushes to `master`, pull requests (including those from forks), and manual runs. The preview URL appears as a `netlify/deploy` status on the commit that was built.

The build runs in [`ci.yml`](.github/workflows/ci.yml) and hands the HTML to [`deploy.yml`](.github/workflows/deploy.yml) as an artifact. The credentials live in the deploy workflow, which is what lets a pull request from a fork build and preview.


## 日本語版(このフォーク)について

(この節は `ja-verso` ブランチの暫定版です。移植の途中で、内容は今後変わります。)

このブランチ(`ja-verso`)は、upstream の Verso 版(`book/FPLean/*.lean`)に日本語訳を載せる試みです。英語版は [leanprover/fp-lean](https://github.com/leanprover/fp-lean) で、このリポジトリは [stockedge/fp-lean-ja](https://github.com/stockedge/fp-lean-ja) のブランチです。公式の翻訳ではありません。旧 mdBook 版の日本語訳は `main` ブランチにあります。

* 原著: *Functional Programming in Lean*、David Thrane Christiansen。Copyright Microsoft Corporation 2023 および Lean FRO, LLC 2023-2026。
* ライセンス: [クリエイティブ・コモンズ 表示 4.0 国際(CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/deed.ja)。upstream と同じです。原著者と Lean FRO への帰属表示を残してください。変更(日本語訳、ビルド設定の変更)は、git の履歴で確認できます。
* 日本語訳の元は、[lean-ja/fp-lean-ja](https://github.com/lean-ja/fp-lean-ja)(アーカイブ済み)の翻訳者の方々による訳です。git の履歴にコミット作者として記録されている名前は、Seasawher、s-taiga、Kitamado、aconite-ac、aconite、Yuki Imamura、imamuray、ihuku、Ondanaoto、nesken7777 です(翻訳以外のコミットも含みます)。
* 流用している訳の出典(lean-ja/fp-lean-ja を元にしたフォークの `gemini-retranslate` ブランチ)には、原書に訳がなかった箇所を Google の Gemini 4 Hydrogen で機械翻訳した部分と、訳の誤り 10 項目を Anthropic の Claude で直した部分が含まれます。人によるレビューはしていません。
* このブランチには、まだ機械翻訳の文は入っていません。upstream の更新で新しくなった段落や、変わった段落は、今後 Gemini 4 Hydrogen などの AI で訳して埋める予定です。それまで、その段落は英語のままです。
* 訳文の対応は、upstream の `5c905a9`(Verso 版)の段落ごとに、旧訳の英文と完全に一致したものだけを流用しています。流用できなかった段落は、現時点では英語のままのものがあります。
* ビルド方法は上の説明と同じです(`book` ディレクトリで `lake exe fp-lean`)。
