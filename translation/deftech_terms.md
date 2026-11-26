# deftech / tech の用語表

`{deftech}_X_` と `{tech}[X]` は、X を Verso が正規化(小文字化、`ies`→`y`、末尾の `s` を除く、ハイフンと空白の統一)した値で対応づける。
日本語にしても、deftech 側と tech 側で**同じ字面**でなければビルドが失敗する(`No term def with key ...`)。
優先順位は、旧訳・ja md に定訳がある語 > GLOSSARY_verso.md > 一般的な訳語。`{tech}` は 3 件ですべて string slice。
`_語_` の中の語は用語集機構(translate_gemini.py の extract_glossary)に拾われないので、該当段落の context に「用語指定」を足して Gemini に渡す。

| 英語キー(正規化後) | 出現形 | 日本語(deftech と tech で共通) | 根拠 |
| :-- | :-- | :-- | :-- |
| universes à la russell | universes à la Russell | Russell風宇宙 | 既訳(旧訳 UniversePattern「**Russell風宇宙**（universes à la Russell）」)。GLOSSARY_verso.md と一致 |
| universes à la tarski | universes à la Tarski | Tarski風ユニバース | 既訳(旧訳「**Tarski風ユニバース**」)。GLOSSARY_verso.md と一致。Russell は「宇宙」、Tarski は「ユニバース」で混在している(terms_decided.md §4、要レビュー)が、既訳優先で固定 |
| product type | product types | 直積型 | 既訳(旧訳「**直積型**（product type）」)。GLOSSARY の product type と一致。ja md 全体で 7 か所 |
| string slice | string slices / string slice | 文字列スライス | GLOSSARY_verso.md(terms_decided.md §1。Rust の定訳)。既訳なし。deftech 1 件と tech 3 件で同じ字面にする(これだけが相互参照で実際に使われる) |
| range | range | 範囲 | GLOSSARY_verso.md(既訳に「範囲外」「範囲内」が 47 か所) |
| left associative | left associative | 左結合 | 既訳(旧訳「**左結合** 演算子」、「左結合、右結合演算子」) |
| precedence | precedence | 優先順位 | 既訳(旧訳「新しい中置演算子の **優先順位**」。ja md 全体で 11 か所)。GLOSSARY の precedence =(演算子の)優先順位 と一致 |
| inorder numbering | inorder numbering | 通り順 | 既訳(旧訳「木の **通り順** （inorder numbering）」。ja md 全体で 5 か所) |
| monad | monad | モナド | 既訳(旧訳「**モナド**（monad）」) |
| turnstile | turnstile | ターンスタイル | 既訳(旧訳「**ターンスタイル**」) |
| identity monad | identity monad | 恒等モナド | 既訳(旧訳「**恒等モナド**（identity monad）」。ja md 全体で 10 か所) |
| functional induction | functional induction | 関数帰納法 | GLOSSARY_verso.md / terms_decided.md §1(新規に決めた語。既訳なし、要レビュー) |
| logical connective | logical connectives | 論理結合子 | 既訳(旧訳「**論理結合子**（logical connectives）」。ja md 全体で 4 か所) |
| overloading | overloading | オーバーロード | 既訳(旧訳「オーバーロード（overload）機構」。GLOSSARY の overload = オーバーロード) |
| type class | type classes | 型クラス | 既訳(旧訳「**型クラス**（type class）」) |
| coercion | coercions | 型強制 | 既訳(旧訳「**型強制**（coercion）」。ja md 全体で 14 か所) |
| method | methods / method | メソッド | 既訳(旧訳「**メソッド**（method）」)。Pos の `{deftech}_methods_` と Summary の `{deftech}_method_` は正規化後に同じキーなので同じ語にする |
| boolean equality | Boolean equality | 真偽値の同値 | 既訳(旧訳「**真偽値の同値**（Boolean equality）」) |
| propositional equality | Propositional equality | 命題の同値 | 既訳(旧訳「**命題の同値**（Propositional equality）」) |
| functor | functor | 関手 | 既訳(旧訳「**関手**（functor）」。ja md 全体で 54 か所。GLOSSARY の applicative functor = アプリカティブ関手) |
| instance | instance | インスタンス | 既訳(旧訳「**インスタンス**」。ja md 全体で 389 か所) |
| input parameter | input parameters | 入力パラメータ | 既訳(旧訳「**入力パラメータ**」)。GLOSSARY の input parameter と一致 |
| output parameter | output parameters | 出力パラメータ | 既訳(旧訳「**出力パラメータ**」)。GLOSSARY の output parameter と一致 |
