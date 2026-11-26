module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Intro"


#doc (Manual) "関数と定義" =>
%%%
tag := "functions-and-definitions"
file := "Functions-and-Definitions"
%%%

:::paragraph
Lean では、定義は {kw}`def` というキーワードを使って導入されます。例えば、文字列 {anchorTerm helloNameVal}`"Hello"` を指す名前として {anchorTerm helloNameVal}`hello` を定義するには、こう書きます：

```anchor hello
def hello := "Hello"
```

Lean では、新しい名前は {anchorTerm helloNameVal}`=` ではなくコロンと等号を組み合わせた記号 {anchorTerm hello}`:=` を使って定義されます。これは、{anchorTerm helloNameVal}`=` が既存の式同士の等式を表すのに使われるためで、異なる演算子を使うことで混乱を防ぐことができます。
:::

:::paragraph
{anchorTerm helloNameVal}`hello` の定義の場合、{anchorTerm helloNameVal}`"Hello"` という式は単純なので、Lean は定義の型を自動的に判断することができます。しかし、ほとんどの定義はそれほど単純ではないので、通常は型を注釈する必要があります。これは、定義する名前の後にコロンを使って行います：

```anchor lean
def lean : String := "Lean"
```

:::

:::paragraph
名前が定義されたら、それを使うことができます。

```anchor helloLean
#eval String.append hello (String.append " " lean)
```

以下を出力し、

```anchorInfo helloLean
"Hello Lean"
```

Lean では、定義されるまである名前を使うことはできません。
:::

多くの言語では、関数の定義には他の値の定義とは異なる構文を使用します。例えば、Python の関数定義は {kw}`def` キーワードで始まりますが、他の定義は等号で定義されます。Lean では、関数も他の値と同じ {kw}`def` キーワードを使って定義されます。それにもかかわらず、{anchorTerm helloNameVal}`hello` のような定義は、呼び出されるたびに同等の結果を返すゼロ引数関数ではなく、その値を_直接_参照する名前を導入しています。

# 関数の定義
%%%
tag := "defining-functions"
%%%

:::paragraph
Lean で関数を定義するには様々な方法があります。最もシンプルな方法は、関数の引数を定義型の前にスペースで区切って置くことです。例えば、引数に1を加える関数はこう書けます：

```anchor add1
def add1 (n : Nat) : Nat := n + 1
```

この関数を {kw}`#eval` でテストすると、予想通り {anchorInfo add1_7}`8` が得られます：

```anchor add1_7
#eval add1 7
```

:::

:::paragraph
関数が各引数の間にスペースを書くことで複数の引数に適用されるように、複数の引数を受け付ける関数は、引数の名前と型の間にスペースを入れることで定義されます。関数 {anchorName maximum}`maximum` は、2つの引数の最大値を返すもので、2つの {anchorName maximum}`Nat` 型引数 {anchorName Nat}`n` と {anchorName maximum}`k` を取り、{anchorName maximum}`Nat` を返します。

```anchor maximum
def maximum (n : Nat) (k : Nat) : Nat :=
  if n < k then
    k
  else n
```

同様に、関数 {anchorName spaceBetween}`spaceBetween` は2つの文字列の間にスペースを入れて連結します。

```anchor spaceBetween
def spaceBetween (before : String) (after : String) : String :=
  String.append before (String.append " " after)
```

:::

:::paragraph
{anchorName maximum_eval}`maximum` のような定義された関数が引数とともに提供されると、結果は、まず引数名を与えられた値に置き換え、次に本体を評価するというように決定されます。例えば：

```anchorEvalSteps maximum_eval
maximum (5 + 8) (2 * 7)
===>
maximum 13 14
===>
if 13 < 14 then 14 else 13
===>
14
```

:::

自然数、整数、文字列を表す式は、それぞれ {anchorName Nat}`Nat`、{anchorName Positivity}`Int`、{anchorName Book}`String` 型を持ちます。{anchorName Nat}`Nat` を受け取って {anchorName Bool}`Bool` を返す関数は {anchorTerm evenFancy}`Nat → Bool` 型を持ち、2つの {anchorName Nat}`Nat` を受け取って {anchorName Nat}`Nat` を返す関数は {anchorTerm currying}`Nat → Nat → Nat` 型を持ちます。

特別な場合として、Lean は関数名が {kw}`#check` で直接使われた場合、その関数のシグネチャを返します。{anchorTerm add1sig}`#check add1` と入力すると、{anchorInfo add1sig}`add1 (n : Nat) : Nat` が得られます。しかし、関数名を括弧で囲むことで関数の型を示すように Lean を「騙す」ことができます。したがって {anchorTerm add1type}`#check (add1)` は {anchorInfo add1type}`add1 : Nat → Nat` という出力を返し、{anchorTerm maximumType}`#check (maximum)` は {anchorInfo maximumType}`maximum : Nat → Nat → Nat` という出力を返します。この矢印は ASCII の代替矢印 {anchorTerm add1typeASCII}`->` で書くこともできるので、先の関数型はそれぞれ {anchorTerm add1typeASCII}`example : Nat -> Nat := add1`、{anchorTerm maximumTypeASCII}`example : Nat -> Nat -> Nat := maximum` と書くことができます。

舞台裏では、すべての関数は実際にはちょうど1つの引数を受け付けます。複数の引数を取るように見える {anchorName maximum3Type}`maximum` 関数などは、実際には1つの引数を取って新しい関数を返す関数です。この新しい関数は次の引数を取り、その処理は引数がなくなるまで続きます。これは、複数の引数を持つ関数に1つの引数を与えることでわかります：{anchorTerm maximum3Type}`#check maximum 3` は {anchorInfo maximum3Type}`maximum 3 : Nat → Nat` を返し、{anchorTerm stringAppendHelloType}`#check spaceBetween "Hello "` は {anchorInfo stringAppendHelloType}`spaceBetween "Hello " : String → String` を返します。複数引数の関数を実装するために関数を返す関数を使うことを、数学者のハスケル・カリー(Haskell Curry)にちなんで_カリー化_(currying)と呼びます。矢印は右結合です。つまり、{anchorTerm currying}`Nat → Nat → Nat` に括弧を付けるなら {anchorTerm currying}`Nat → (Nat → Nat)` となります。

## 演習問題
%%%
tag := "function-definition-exercises"
%%%

 * 関数 {anchorName joinStringsWithEx}`joinStringsWith` を {anchorTerm joinStringsWith}`String → String → String → String` 型の関数であって、その第一引数を第二引数と第三引数の間に配置して新しい文字列を作成するようなものとして定義してください。{anchorEvalStep joinStringsWithEx 0}`joinStringsWith ", " "one" "and another"` は {anchorEvalStep joinStringsWithEx 1}`"one, and another"` に等しくなるはずです。
 * {anchorTerm joinStringsWith}`joinStringsWith ": "` の型は何でしょうか？ Lean で答えを確認してください。
 * 与えられた高さ、幅、奥行きを持つ直方体の体積を計算する関数 {anchorName volume}`volume` を {anchorTerm volume}`Nat → Nat → Nat → Nat` 型の関数として定義してください。

# 型の定義
%%%
tag := "defining-types"
%%%

ほとんどの型付きプログラミング言語には、C 言語の {c}`typedef` のように、型のエイリアスを定義する手段があります。しかし Lean では、型は言語の第一級の部分であり、他の式と同じように扱われます。これは、定義が他の値を参照するのと同様に、型を参照できることを意味します。

:::paragraph
例えば、{anchorName StringTypeDef}`String` が入力するには長すぎる場合、より短い省略形 {anchorName StringTypeDef}`Str` を定義することができます：

```anchor StringTypeDef
def Str : Type := String
```

そうすれば、{anchorName StringTypeDef}`String` の代わりに {anchorName aStr}`Str` を定義の型として使うことができます：

```anchor aStr
def aStr : Str := "This is a string."
```

:::

これが機能するのは、型が Lean の他の部分と同じルールに従うからです。型は式であり、式の中では、定義された名前はその定義に置き換えることができます。{anchorName aStr}`Str` は {anchorName Book}`String` に等しいと定義されているので、{anchorName aStr}`aStr` の定義は意味をなしています。

## 見るかもしれないメッセージ
%%%
tag := "abbrev-vs-def"
%%%

:::paragraph
型を定義するとき、Lean がオーバーロードされた整数リテラルをサポートする方法との兼ね合いで、より複雑な挙動をすることがあります。{anchorName NaturalNumberTypeDef}`Nat` が短すぎる場合は、{anchorName NaturalNumberTypeDef}`NaturalNumber` という長い名前を定義することができます：

```anchor NaturalNumberTypeDef
def NaturalNumber : Type := Nat
```

しかし、{anchorName NaturalNumberTypeDef}`Nat` の代わりに {anchorName NaturalNumberTypeDef}`NaturalNumber` を定義の型として使っても、期待した効果は得られません。例えば、以下のように定義したとします：

```anchor thirtyEight
def thirtyEight : NaturalNumber := 38
```

これは次のようなエラーになります：

```anchorError thirtyEight
failed to synthesize instance of type class
  OfNat NaturalNumber 38
numerals are polymorphic in Lean, but the numeral `38` cannot be used in a context where the expected type is
  NaturalNumber
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

:::

このエラーは、Lean が数値リテラルの_オーバーロード_（overload）を許可しているために発生します。ある型に対して数値リテラルのオーバーロードを適切に設定することで、自然数リテラルはあたかもその型がシステムに組み込まれているかのように、新しい型に使用することができます。これは、数学の表現を便利にするという Lean の使命の一部です。数学でも分野によって、数字をまったく異なる概念を表すのに使っています。このオーバーロードを可能にするための機能は、定義された名前をすべてその定義に置き換える前に、オーバーロードを探します。それが上のエラーメッセージを引き起こします。

:::paragraph
このエラーを回避する1つの方法は、定義の右側に {anchorName thirtyEightFixed}`Nat` 型を指定し、{anchorName thirtyEightFixed}`Nat` のオーバーロード・ルールを {anchorTerm thirtyEightFixed}`38` に使用させることです：

```anchor thirtyEightFixed
def thirtyEight : NaturalNumber := (38 : Nat)
```

{anchorEvalStep NaturalNumberDef 0}`NaturalNumber` は定義から {anchorEvalStep NaturalNumberDef 1}`Nat` と同じ型なので、この定義は正しく型付けされています。
:::

もう一つの解決策は、{anchorName NaturalNumberDef}`Nat` と同等に機能する {anchorName NaturalNumberDef}`NaturalNumber` のオーバーロードを定義することです。しかし、これには Lean のより高度な機能が必要です。

:::paragraph
最後の解決策は、{kw}`def` の代わりに {kw}`abbrev` を使って {anchorName NaturalNumberDef}`Nat` の新しい名前を定義することです。これで定義された名前をその定義に置き換えるオーバーロード解決が可能になります。{kw}`abbrev` を使って書かれた定義は常に展開されます。例えば

```anchor NTypeDef
abbrev N : Type := Nat
```

としたとき

```anchor thirtyNine
def thirtyNine : N := 39
```

はエラーになりません。
:::

舞台裏では、オーバーロードの解決時に、_展開可能_（unfoldable）であると内部でマークされる定義もあれば、そうでない定義もあります。展開される定義は_簡約可能_（reducible）と呼ばれます。Lean をスケールさせるためには、定義の展開可能性のコントロールが不可欠です：すべての定義を完全に展開すると、型が非常に大きくなり、機械が処理するのに時間がかかりますし、ユーザにとっても理解しづらいものになります。{kw}`abbrev` で生成された定義は reducible であるとマークされます。
