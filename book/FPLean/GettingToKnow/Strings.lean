module
public import VersoManual
import FPLean.Examples



open Verso.Genre Manual
open Verso Code External

open FPLean
example_module Examples.Strings

set_option verso.exampleProject "../examples"

set_option verso.exampleModule "Examples.Strings"

#doc (Manual) "文字・文字列・スライス" =>
%%%
tag := "chars-strings-slices"
file := "Characters___-Strings___-and-Slices"
%%%

Lean では、文字列は Unicode テキストを含みます。具体的には、文字列は文字の並びであり、文字は Unicode コードポイントです。文字列はダブルクォートで囲み、個々の文字はシングルクォートで囲んで記述します。文字列の型は {anchorName names}`String` で、文字の型は {anchorName names}`Char` です。

:::paragraph
文字列は {anchorTerm helloWorld}`++` 演算子で連結できます：
```anchor helloWorld
#eval "Hello, " ++ "world"
```
```anchorInfo helloWorld
"Hello, world"
```

{anchorName pushExplicit}`String.push` を使うと、文字列の末尾に文字を追加できます：
```anchor pushExplicit
#eval String.push "Hello" '!'
```
```anchorInfo pushExplicit
"Hello!"
```

この関数は、構造体のアクセサで使われる {ref "behind-the-scenes"}[ドット記法] でも呼び出せます：
```anchor push
#eval "Hello".push '!'
```
```anchorInfo push
"Hello!"
```
:::


# スライス
%%%
tag := "string-slices"
%%%

文字列は、UTF-8エンコーディングのバイト配列と、キャッシュされた文字数の組で表現されます。そのため、文字列から1文字削除するだけでも、残りの文字が新しい文字列にコピーされることがあります。

小さく組み合わせ可能な部品で文字列処理のコードを書けるように、多くの文字列操作は {deftech}_文字列スライス_（string slices）を返します。文字列スライスは、別の文字列の一部の領域です。文字列スライスの型は {anchorName names}`String.Slice` です。スライスには、文字列への参照とスライスの開始位置・終了位置が含まれます。複数のスライスで同じ文字列を共有できます。文字列の前置を取り除くような操作では、新しい文字列を割り当てずにスライスを返します。文字列 API の大部分も、スライス向けに実装されています。

スライスを返す操作には次のようなものがあります。{anchorName names}`String.trimAscii` は、文字列の先頭と末尾からスペース・タブ・改行・復帰文字を取り除いたスライスを返します。{anchorName names}`String.drop` と {anchorName names}`String.dropEnd` は、文字列の先頭または末尾から指定された文字数を取り除きます。{anchorName names}`String.dropWhile` と {anchorName names}`String.dropEndWhile` は、パターンに一致するすべての文字を、それぞれ文字列の先頭または末尾から取り除きます。文字列の検索に使うパターンは、{ref "pattern-matching"}[パターンマッチ]で使うものとは相異なります。文字列 API では、パターンは一致させる文字や特定の部分文字列を指定する関数の引数です。文字列スライス API にも、スライスを生成する文字列関数がすべて含まれています。そのため、途中で文字列がコピーされる恐れなく、文字列操作を段階的な一連の手順として記述できます。

:::paragraph
このコードは、中間の文字列を割り当てずに、文字列の先頭と末尾から文字を削除します：
```anchor copy
#eval (("small tortoiseshell".drop 6).dropEnd 5).copy
```
```anchorInfo copy
"tortoise"
```
関数 {anchorName names}`String.Slice.copy` は、スライスが指す元の文字列の領域のコピーを返します。最初に {anchorName names}`String.drop` を呼び出すとスライスが返り、{anchorName names}`String.Slice.dropEnd` を呼び出すと調整されたスライスが返ります。最後に {anchorName copy}`copy` を呼び出すと、再び文字列が生成されます。
:::

文字列とは異なり、スライスは文字数をキャッシュしません。文字の UTF-8エンコーディングは複数バイトを占めることがあるため、文字列スライスの長さを効率的に調べる方法はありません。ただし、空かどうかは {anchorName names}`String.Slice.isEmpty` で確認できます。

# マッチング
%%%
tag := "string-matching"
%%%


{anchorName names}`String.dropWhile` や {anchorName names}`String.dropEndWhile` のように文字列の一部と一致させる関数は、オーバーロードされています。さまざまな異なる_パターン_（pattern）を渡して呼び出すことができ、それぞれ独自の方法で部分文字列と一致させます。

:::paragraph
パターンには文字を指定でき、その場合はその文字が連続する箇所が削除されます：
```anchor dropEndWhileChar
#eval "red admiral".dropEndWhile 'l'
```
```anchorInfo dropEndWhileChar
red admira
```
出力が引用符で囲まれていないのは、これが文字列スライスだからです。文字列スライスは前後に引用符を付けずに表示されます。パターンには文字列も指定でき、その場合は文字列全体が連続する箇所が削除されます：
```anchor dropWhileString
#eval "the the butterfly".dropWhile "the "
```
```anchorInfo dropWhileString
butterfly
```
不完全な一致は削除されません：
```anchor dropWhileString2
#eval ("a gray grayling".drop 2).dropWhile "gray "
```
```anchorInfo dropWhileString2
grayling
```
パターンには、{anchorName names}`true` または {anchorName names}`false` を返す関数も指定できます。関数が {anchorName names}`false` を返すまで文字が削除されます。末尾のスペースが残っていることを示すため、スライスは文字列に変換されています：
```anchor dropEndWhileFun
#eval ("red admiral".dropEndWhile Char.isAlpha).copy
```
```anchorInfo dropEndWhileFun
"red "
```
:::


# よくあるエラー
%%%
tag := "string-messages-you-may-meet"
%%%

オーバーロードされた文字列一致関数は、本書の後半で説明する機能、すなわち {ref "type-classes"}[型クラス] と {ref "dependent-types"}[依存型] を用いて実装されています。Lean のこれらの機能を学ぶ前に、読み方を覚えておくと特に役立つエラーメッセージが2つあります。

:::paragraph
パターンなしで関数を呼び出すと、エラーになります：
```anchor dropEndWhileNoArg
#eval "red admiral".dropEndWhile
```
```anchorError dropEndWhileNoArg
don't know how to synthesize implicit argument `ρ`
  @String.dropEndWhile ?m.2 "red admiral"
context:
⊢ Type
```
このエラーは、パターンが指定されていないため、使用するパターンの型を Lean が判別できないことを示しています。パターンを指定すれば修正できます。
:::


:::paragraph
有効なパターンではない引数を渡して関数を呼び出すと、コンパイル時エラーが発生します：
```anchor dropEndWhileListArg
#eval "12345abcde".dropEndWhile [12]
```
```anchorError dropEndWhileListArg
failed to synthesize instance of type class
  String.Slice.Pattern.BackwardPattern [12]

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
このエラーメッセージは、{anchorName names}`String.dropEndWhile` がパターン {anchorTerm dropEndWhileListArg}`[12]` に対してオーバーロードされていないことを意味します。関数・文字・文字列などの意味のあるパターンを指定すれば修正できます。
:::
