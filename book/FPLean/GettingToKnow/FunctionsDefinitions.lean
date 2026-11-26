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
In Lean, definitions are introduced using the {kw}`def` keyword.
For instance, to define the name {anchorTerm helloNameVal}`hello` to refer to the string {anchorTerm helloNameVal}`"Hello"`, write:

```anchor hello
def hello := "Hello"
```

Lean では、新しい名前は {anchorTerm helloNameVal}`=` ではなくコロンと等号を組み合わせた記号 {anchorTerm hello}`:=` を使って定義されます。これは、{anchorTerm helloNameVal}`=` が既存の式同士の等式を表すのに使われるためで、異なる演算子を使うことで混乱を防ぐことができます。
:::

:::paragraph
In the definition of {anchorTerm helloNameVal}`hello`, the expression {anchorTerm helloNameVal}`"Hello"` is simple enough that Lean is able to determine the definition's type automatically.
However, most definitions are not so simple, so it will usually be necessary to add a type.
This is done using a colon after the name being defined:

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

Testing this function with {kw}`#eval` gives {anchorInfo add1_7}`8`, as expected:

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

Similarly, the function {anchorName spaceBetween}`spaceBetween` joins two strings with a space between them.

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

As a special case, Lean returns a function's signature when its name is used directly with {kw}`#check`.
Entering {anchorTerm add1sig}`#check add1` yields {anchorInfo add1sig}`add1 (n : Nat) : Nat`.
However, Lean can be “tricked” into showing the function's type by writing the function's name in parentheses, which causes the function to be treated as an ordinary expression, so {anchorTerm add1type}`#check (add1)` yields {anchorInfo add1type}`add1 : Nat → Nat` and {anchorTerm maximumType}`#check (maximum)` yields {anchorInfo maximumType}`maximum : Nat → Nat → Nat`.
This arrow can also be written with an ASCII alternative arrow {anchorTerm add1typeASCII}`->`, so the preceding function types can be written {anchorTerm add1typeASCII}`example : Nat -> Nat := add1` and {anchorTerm maximumTypeASCII}`example : Nat -> Nat -> Nat := maximum`, respectively.

Behind the scenes, all functions actually expect precisely one argument.
Functions like {anchorName maximum3Type}`maximum` that seem to take more than one argument are in fact functions that take one argument and then return a new function.
This new function takes the next argument, and the process continues until no more arguments are expected.
This can be seen by providing one argument to a multiple-argument function: {anchorTerm maximum3Type}`#check maximum 3` yields {anchorInfo maximum3Type}`maximum 3 : Nat → Nat` and {anchorTerm stringAppendHelloType}`#check spaceBetween "Hello "` yields {anchorInfo stringAppendHelloType}`spaceBetween "Hello " : String → String`.
Using a function that returns a function to implement multiple-argument functions is called _currying_ after the mathematician Haskell Curry.
Function arrows associate to the right, which means that {anchorTerm currying}`Nat → Nat → Nat` should be parenthesized {anchorTerm currying}`Nat → (Nat → Nat)`.

## 演習問題
%%%
tag := "function-definition-exercises"
%%%

 * Define the function {anchorName joinStringsWithEx}`joinStringsWith` with type {anchorTerm joinStringsWith}`String → String → String → String` that creates a new string by placing its first argument between its second and third arguments. {anchorEvalStep joinStringsWithEx 0}`joinStringsWith ", " "one" "and another"` should evaluate to {anchorEvalStep joinStringsWithEx 1}`"one, and another"`.
 * {anchorTerm joinStringsWith}`joinStringsWith ": "` の型は何でしょうか？ Lean で答えを確認してください。
 * 与えられた高さ、幅、奥行きを持つ直方体の体積を計算する関数 {anchorName volume}`volume` を {anchorTerm volume}`Nat → Nat → Nat → Nat` 型の関数として定義してください。

# 型の定義
%%%
tag := "defining-types"
%%%

ほとんどの型付きプログラミング言語には、C 言語の {c}`typedef` のように、型のエイリアスを定義する手段があります。しかし Lean では、型は言語の第一級の部分であり、他の式と同じように扱われます。これは、定義が他の値を参照するのと同様に、型を参照できることを意味します。

:::paragraph
For example, if {anchorName StringTypeDef}`String` is too much to type, a shorter abbreviation {anchorName StringTypeDef}`Str` can be defined:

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

This error occurs because Lean allows number literals to be _overloaded_.
When it makes sense to do so, natural number literals can be used for new types, just as if those types were built in to the system.
This is part of Lean's mission of making it convenient to represent mathematics, and different branches of mathematics use number notation for very different purposes.
The specific feature that allows this overloading does not replace all defined names with their definitions before looking for overloading, which is what leads to the error message above.

:::paragraph
このエラーを回避する1つの方法は、定義の右側に {anchorName thirtyEightFixed}`Nat` 型を指定し、{anchorName thirtyEightFixed}`Nat` のオーバーロード・ルールを {anchorTerm thirtyEightFixed}`38` に使用させることです：

```anchor thirtyEightFixed
def thirtyEight : NaturalNumber := (38 : Nat)
```

The definition is still type-correct because {anchorEvalStep NaturalNumberDef 0}`NaturalNumber` is the same type as {anchorEvalStep NaturalNumberDef 1}`Nat`—by definition!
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

Behind the scenes, some definitions are internally marked as being unfoldable during overload resolution, while others are not.
Definitions that are to be unfolded are called _reducible_.
Control over reducibility is essential to allow Lean to scale: fully unfolding all definitions can result in very large types that are slow for a machine to process and difficult for users to understand.
Definitions produced with {kw}`abbrev` are marked as reducible.
