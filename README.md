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

このリポジトリの `main` ブランチ(開発ブランチ `ja-verso` と同じ内容)は、[leanprover/fp-lean](https://github.com/leanprover/fp-lean)(Verso 版)の日本語訳です。原著は David Thrane Christiansen による *Functional Programming in Lean* で、Copyright Microsoft Corporation 2023 および Lean FRO, LLC 2023-2026 です。公式の翻訳ではありません。

* ライセンス: [クリエイティブ・コモンズ 表示 4.0 国際(CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/deed.ja)。upstream と同じで、上の原著のライセンス表記はそのまま維持しています。原著者と Lean FRO への帰属表示を残してください。変更(日本語訳、ビルド設定の変更)は git の履歴で確認できます。
* 訳の出所(全 2,760 段落):
  * 旧 mdBook 版の訳の再利用 1,896 段落。元は [lean-ja/fp-lean-ja](https://github.com/lean-ja/fp-lean-ja)(アーカイブ済み)の翻訳者の方々による訳です。git の履歴にコミット作者として記録されている名前は、Seasawher、s-taiga、Kitamado、aconite-ac、aconite、Yuki Imamura、imamuray、ihuku、Ondanaoto、nesken7777 です(翻訳以外のコミットも含みます)。
  * Gemini 4 Hydrogen(agy 経由)による改訂または新訳 864 段落(旧訳の英文と一致しなかった段落、旧訳になかった段落、レビュー後の再訳を含む)。
  * Claude による独立レビューと、機械的な用語の統一・体裁の整形。
  * 段落ごとの出所は [`translation/provenance.jsonl`](translation/provenance.jsonl) にあります。用語の統一の記録は `translation/term_unify_log.md`、`{deftech}` の対応は `translation/deftech_terms.md` です。
* **人によるレビューはまだしていません。**
* 旧 mdBook 版の日本語訳は、`mdbook-legacy` ブランチ(タグ `mdbook-legacy-2026-11`)に保存してあります。旧版の PDF はリリース `ja-complete-2026-11` にあります。この Verso 版の PDF とビルド済み HTML は、リリース `ja-verso-2026-11` にあります。
* ビルド方法: `cd book && lake exe fp-lean --depth 2`(Lean のツールチェーンは upstream の指定どおり)。出力は `book/_out/html-multi` です。
* 既知の問題:
  * 軽微な訳の揺れがあります。
  * 「強制」と「型強制」が混在しています(coercion の訳)。
  * コード内のコメントは英語のままです。
  * 見出しの ID が `_` の列になっています(日本語の見出しから ID を作れないため)。
  * 新しく加えた用語は、レビューが必要です。
