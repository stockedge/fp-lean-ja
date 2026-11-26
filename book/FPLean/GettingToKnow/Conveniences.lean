module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Intro"


#doc (Manual) "その他の便利な機能" =>
%%%
tag := "getting-to-know-conveniences"
file := "Additional-Conveniences"
%%%

Leanにはプログラムをより簡潔にする便利な機能がたくさんあります。

# Automatic Implicit Parameters
%%%
tag := "automatic-implicit-parameters"
%%%

:::paragraph
When writing polymorphic functions in Lean, it is typically not necessary to list all the implicit parameters.
Instead, they can simply be mentioned.
If Lean can determine their type, then they are automatically inserted as implicit parameters.
In other words, the previous definition of {anchorName lengthImp}`length`:

```anchor lengthImp
def length {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | y :: ys => Nat.succ (length ys)
```

{anchorTerm lengthImp}`{α : Type}` を書かずに定義できます：

```anchor lengthImpAuto
def length (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | y :: ys => Nat.succ (length ys)
```

This can greatly simplify highly polymorphic definitions that take many implicit parameters.

:::

# パターンマッチによる定義
%%%
tag := "pattern-matching-definitions"
%%%

{kw}`def` で関数を定義するとき、引数に名前をつけてもすぐにパターンマッチに適用してしまうケースはよくあります。例えば、{anchorName lengthImpAuto}`length` では引数 {anchorName lengthImpAuto}`xs` は {kw}`match` でのみ使用されます。このような状況では、引数に名前を付けずに {kw}`match` 式のケースを直接書くことができます。

:::paragraph
最初のステップは、引数の型をコロンの右側に移動させることです。例えば {anchorName lengthMatchDef}`length` の型は {anchorTerm lengthMatchDef}`List α → Nat` となります。次に、{lit}`:=` をパターンマッチの各ケースで置き換えます：

```anchor lengthMatchDef
def length : List α → Nat
  | [] => 0
  | y :: ys => Nat.succ (length ys)
```

This syntax can also be used to define functions that take more than one argument.
In this case, their patterns are separated by commas.
For instance, {anchorName drop}`drop` takes a number $`n` and a list, and returns the list after removing the first $`n` entries.

```anchor drop
def drop : Nat → List α → List α
  | Nat.zero, xs => xs
  | _, [] => []
  | Nat.succ n, x :: xs => drop n xs
```

:::

:::paragraph

名前の付いた引数とパターンを同じ定義で使用することもできます。例えば、デフォルト値とオプション値を受け取り、オプション値が {anchorName fromOption}`none` の場合はデフォルト値を返す関数を書くことができます：

```anchor fromOption
def fromOption (default : α) : Option α → α
  | none => default
  | some x => x
```

この関数は標準ライブラリに {anchorTerm fragments}`Option.getD` という名前で定義されており、ドット記法で呼び出すことができます：

```anchor getD
#eval (some "salmonberry").getD ""
```


```anchorInfo getD
"salmonberry"
```


```anchor getDNone
#eval none.getD ""
```


```anchorInfo getDNone
""
```

:::

# ローカル定義
%%%
tag := "local-definitions"
%%%

計算の途中のステップに名前を付けると便利なことが多いものです。多くの場合、こうした中間値はそれだけで有用な概念を表しており、明示的に名前をつけることでプログラムを読みやすくすることができます。また中間値が複数回使われる場合もあります。ほかの多くの言語と同じように、Leanにて同じコードを2回書くと2回計算されることになる一方で、結果を変数に保存すると計算結果が保存されて再利用されることになります。

:::paragraph

For instance, {anchorName unzipBad}`unzip` is a function that transforms a list of pairs into a pair of lists.
When the list of pairs is empty, then the result of {anchorName unzipBad}`unzip` is a pair of empty lists.
When the list of pairs has a pair at its head, then the two fields of the pair are added to the result of unzipping the rest of the list.
This definition of {anchorName unzipBad}`unzip` follows that description exactly:

```anchor unzipBad
def unzip : List (α × β) → List α × List β
  | [] => ([], [])
  | (x, y) :: xys =>
    (x :: (unzip xys).fst, y :: (unzip xys).snd)
```

残念ながら、このコードには問題があります: これは必要以上に遅いのです。ペアのリストの各要素が2回の再帰呼び出しを行うため、この関数には指数関数的な時間がかかります。しかし、どちらの再帰呼び出しも結果は同じであるため、再帰呼び出しを2回行う必要はありません。
:::

:::paragraph
In Lean, the result of the recursive call can be named, and thus saved, using {kw}`let`.
Local definitions with {kw}`let` resemble top-level definitions with {kw}`def`: it takes a name to be locally defined, arguments if desired, a type signature, and then a body following {lit}`:=`.
After the local definition, the expression in which the local definition is available (called the _body_ of the {kw}`let`-expression) must be on a new line, starting at a column in the file that is less than or equal to that of the {kw}`let` keyword.
A local definition with {kw}`let` in {anchorName unzip}`unzip` looks like this:

```anchor unzip
def unzip : List (α × β) → List α × List β
  | [] => ([], [])
  | (x, y) :: xys =>
    let unzipped : List α × List β := unzip xys
    (x :: unzipped.fst, y :: unzipped.snd)
```

{kw}`let` を1行で使用するには、ローカル定義と本体をセミコロンで区切ります。
:::

:::paragraph
{kw}`let` を使用したローカル定義では、1つのパターンでデータ型のすべてのケースにマッチする場合であればパターンマッチを使うこともできます。{anchorName unzip}`unzip` の場合、再帰呼び出しの結果はペアになります。ペアは単一のコンストラクタしか持たないので、{anchorName unzip}`unzipped` という名前をペアのパターンに置き換えることができます：

```anchor unzipPat
def unzip : List (α × β) → List α × List β
  | [] => ([], [])
  | (x, y) :: xys =>
    let (xs, ys) : List α × List β := unzip xys
    (x :: xs, y :: ys)
```

{kw}`let` を使ったパターンをうまく使えば、手作業でアクセサの呼び出しを書くよりもコードを読みやすくすることができます。
:::

:::paragraph
{kw}`let` と {kw}`def` の最大の違いは再帰的な {kw}`let` 定義は {kw}`let rec` と書いて明示的に示さなければならない点です。例えば、リストを反転させる方法の1つに、以下の定義のような再帰的な補助関数を用いるものがあります：

```anchor reverse
def reverse (xs : List α) : List α :=
  let rec helper : List α → List α → List α
    | [], soFar => soFar
    | y :: ys, soFar => helper ys (y :: soFar)
  helper xs []
```

補助関数は入力リストを下向きに進み、そのたびに1つの要素を {anchorName reverse}`soFar` に移動していきます。入力リストの最後に到達すると、{anchorName reverse}`soFar` には入力されたリストの逆順が格納されます。
:::

# 型推論
%%%
tag := "type-inference"
%%%

:::paragraph
In many situations, Lean can automatically determine an expression's type.
In these cases, explicit types may be omitted from both top-level definitions (with {kw}`def`) and local definitions (with {kw}`let`).
For example, the recursive call to {anchorName unzipNT}`unzip` does not need an annotation:

```anchor unzipNT
def unzip : List (α × β) → List α × List β
  | [] => ([], [])
  | (x, y) :: xys =>
    let unzipped := unzip xys
    (x :: unzipped.fst, y :: unzipped.snd)
```

:::

As a rule of thumb, omitting the types of literal values (like strings and numbers) usually works, although Lean may pick a type for literal numbers that is more specific than the intended type.
Lean can usually determine a type for a function application, because it already knows the argument types and the return type.
Omitting return types for function definitions will often work, but function parameters typically require annotations.
Definitions that are not functions, like {anchorName unzipNT}`unzipped` in the example, do not need type annotations if their bodies do not need type annotations, and the body of this definition is a function application.

:::paragraph
明示的な {kw}`match` 式を使用する場合、{anchorName unzipNRT}`unzip` の戻り値の型を省略することができます：

```anchor unzipNRT
def unzip (pairs : List (α × β)) :=
  match pairs with
  | [] => ([], [])
  | (x, y) :: xys =>
    let unzipped := unzip xys
    (x :: unzipped.fst, y :: unzipped.snd)
```

:::

:::paragraph

Generally speaking, it is a good idea to err on the side of too many, rather than too few, type annotations.
First off, explicit types communicate assumptions about the code to readers.
Even if Lean can determine the type on its own, it can still be easier to read code without having to repeatedly query Lean for type information.
Secondly, explicit types help localize errors.
The more explicit a program is about its types, the more informative the error messages can be.
This is especially important in a language like Lean that has a very expressive type system.
Thirdly, explicit types make it easier to write the program in the first place.
The type is a specification, and the compiler's feedback can be a helpful tool in writing a program that meets the specification.
Finally, Lean's type inference is a best-effort system.
Because Lean's type system is so expressive, there is no “best” or most general type to find for all expressions.
This means that even if you get a type, there's no guarantee that it's the _right_ type for a given application.
For instance, {anchorTerm fourteenNat}`14` can be a {anchorName length1}`Nat` or an {anchorName fourteenInt}`Int`:

```anchor fourteenNat
#check 14
```


```anchorInfo fourteenNat
14 : Nat
```


```anchor fourteenInt
#check (14 : Int)
```

```anchorInfo fourteenInt
14 : Int
```

:::

:::paragraph
型注釈が欠落すると、エラーメッセージがわかりづらくなります。{anchorName unzipNoTypesAtAll}`unzip` の定義からすべての型を省略すると：

```anchor unzipNoTypesAtAll
def unzip pairs :=
  match pairs with
  | [] => ([], [])
  | (x, y) :: xys =>
    let unzipped := unzip xys
    (x :: unzipped.fst, y :: unzipped.snd)
```

{kw}`match` 式について以下のようなメッセージが出力されます：

```anchorError unzipNoTypesAtAll
Invalid match expression: This pattern contains metavariables:
  []
```

これは {kw}`match` が受け取った検査対象の値の型を知る必要がありますが、その型が利用できなかったためです。「metavariable（メタ変数）」とはプログラムの未知の部分のことで、エラーメッセージでは {lit}`?m.XYZ` と書かれます。これについては {ref "polymorphism"}[「多相性」節] で解説しています。このプログラムでは、引数の型注釈が必要です。
:::

:::paragraph
非常に単純なプログラムであっても、型注釈を必要とするものがあります。例えば、恒等関数は渡された引数をそのまま返すだけの関数です。引数と型注釈を使うと次のようになります：

```anchor idA
def id (x : α) : α := x
```

Leanはこの戻り値の型を自力で決定できます：

```anchor idB
def id (x : α) := x
```

ここで引数の型を削除すると、以下のエラーを引き起こします：

```anchor identNoTypes
def id x := x
```


```anchorError identNoTypes
Failed to infer type of binder `x`
```
:::

一般的に、「failed to infer（推論に失敗）」のようなメッセージやメタ変数に言及したメッセージは型注釈が足りていないというサインであることが多いです。特にLeanを学習している段階においては、ほとんどの型を明示的に提供することが有用です。

# 一斉パターンマッチ
%%%
tag := "simultaneous-matching"
%%%

:::paragraph

パターンマッチング式は、パターンマッチング定義と同様に、一度に複数の値にマッチすることができます。検査する式とマッチするパターンは、定義に使われる構文と同じようにカンマで区切って記述します。以下は一斉パターンマッチを使用するバージョンの {anchorName dropMatch}`drop` です：

```anchor dropMatch
def drop (n : Nat) (xs : List α) : List α :=
  match n, xs with
  | Nat.zero, ys => ys
  | _, [] => []
  | Nat.succ n , y :: ys => drop n ys
```

:::

:::paragraph

Simultaneous matching resembles matching on a pair, but there is an important difference.
Lean tracks the connection between the expression being matched and the patterns, and this information is used for purposes that include checking for termination and propagating static type information.
As a result, the version of {anchorName sameLengthPair}`sameLength` that matches a pair is rejected by the termination checker, because the connection between {anchorName sameLengthPair}`xs` and {anchorTerm sameLengthPair}`x :: xs'` is obscured by the intervening pair:

```anchor sameLengthPair
def sameLength (xs : List α) (ys : List β) : Bool :=
  match (xs, ys) with
  | ([], []) => true
  | (x :: xs', y :: ys') => sameLength xs' ys'
  | _ => false
```

```anchorError sameLengthPair
fail to show termination for
  sameLength
with errors
failed to infer structural recursion:
Not considering parameter α of sameLength:
  it is unchanged in the recursive calls
Not considering parameter β of sameLength:
  it is unchanged in the recursive calls
Cannot use parameter xs:
  failed to eliminate recursive application
    sameLength xs' ys'
Cannot use parameter ys:
  failed to eliminate recursive application
    sameLength xs' ys'


Could not find a decreasing measure.
The basic measures relate at each recursive call as follows:
(<, ≤, =: relation proved, ? all proofs failed, _: no proof attempted)
              xs ys
1) 1748:28-46  ?  ?
Please use `termination_by` to specify a decreasing measure.
```

Simultaneously matching both lists is accepted:

```anchor sameLengthOk2
def sameLength (xs : List α) (ys : List β) : Bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => sameLength xs' ys'
  | _, _ => false
```

:::

# 整数のパターンマッチ
%%%
tag := "natural-number-patterns"
%%%

:::paragraph

{ref "datatypes-and-patterns"}[「データ型・パターン・再帰」]の節において、{anchorName even}`even` は次のように定義されていました：

```anchor even
def even (n : Nat) : Bool :=
  match n with
  | Nat.zero => true
  | Nat.succ k => not (even k)
```

Just as there is special syntax to make list patterns more readable than using {anchorName length1}`List.cons` and {anchorName length1}`List.nil` directly, natural numbers can be matched using literal numbers and {anchorTerm evenFancy}`+`.
For example, {anchorName evenFancy}`even` can also be defined like this:

```anchor evenFancy
def even : Nat → Bool
  | 0 => true
  | n + 1 => not (even n)
```

この記法では、{anchorTerm evenFancy}`+` パターンの引数は異なる役割を果たします。裏側では、左の引数（上の {anchorName evenFancy}`n` ）は何かしらの数値の {anchorName even}`Nat.succ` パターンの引数になり、右の引数（上の {anchorTerm evenFancy}`1` ）はパターンにラップする {anchorName even}`Nat.succ` の数を決定します。さて、次に {anchorName explicitHalve}`halve` 関数の明示的なパターンでは {anchorName explicitHalve}`Nat` を2で割って余りを落とします：

```anchor explicitHalve
def halve : Nat → Nat
  | Nat.zero => 0
  | Nat.succ Nat.zero => 0
  | Nat.succ (Nat.succ n) => halve n + 1
```

このパターンマッチは数値リテラルと {anchorTerm halve}`+` で置き換えることができます：

```anchor halve
def halve : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halve n + 1
```

この裏側では、上記二つの定義はどちらも完全に等価です。ここで覚えておいてほしいこととして、{anchorTerm halve}`halve n + 1` は {anchorTerm halveParens}`(halve n) + 1` と等価であり、{anchorTerm halveParens}`halve (n + 1)` とは等価ではありません。

:::

:::paragraph

この構文を使う場合、{anchorTerm halveFlippedPat}`+` の第二引数は常に {anchorName halveFlippedPat}`Nat` のリテラルでなければなりません。また加算は可換であるにもかかわらず、パターン内の引数を反転させると次のようなエラーになることがあります：

```anchor halveFlippedPat
def halve : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 + n => halve n + 1
```

```anchorError halveFlippedPat
Invalid pattern(s): `n` is an explicit pattern variable, but it only occurs in positions that are inaccessible to pattern matching:
  .(Nat.add 2 n)
```

この制限により、Leanはパターン内で {anchorTerm halveFlippedPat}`+` 表記を使用する場合はすべて、その基礎となる {anchorName even}`Nat.succ` 表記に変換することができます。

:::

# 無名関数
%%%
tag := "anonymous-functions"
%%%

:::paragraph

Functions in Lean need not be defined at the top level.
As expressions, functions are produced with the {kw}`fun` syntax.
Function expressions begin with the keyword {kw}`fun`, followed by one or more parameters, which are separated from the return expression using {lit}`=>`.
For instance, a function that adds one to a number can be written:

```anchor incr
#check fun x => x + 1
```

```anchorInfo incr
fun x => x + 1 : Nat → Nat
```

型注釈は {kw}`def` と同じように括弧とコロンを使って記述します：

```anchor incrInt
#check fun (x : Int) => x + 1
```


```anchorInfo incrInt
fun x => x + 1 : Int → Int
```

Similarly, implicit parameters may be written with curly braces:

```anchor identLambda
#check fun {α : Type} (x : α) => x
```

```anchorInfo identLambda
fun {α} x => x : {α : Type} → α → α
```

この無名関数式のスタイルはしばしば_ラムダ式_（lambda expression）と呼ばれます、というのもLeanではキーワード {kw}`fun` に対応するプログラミング言語の数学的な記述で使われる典型的な表記法はギリシャ文字のλ（ラムダ）だからです。Leanでも {kw}`fun` の代わりに {kw}`λ` を使うことができますが、{kw}`fun` と書く方が一般的です。

:::

:::paragraph

無名関数は {kw}`def` で使われる複数パターンのスタイルもサポートしています。例えば、ある自然数に対して、もし存在するならそのひとつ前を返す関数は以下のように書けます：

```anchor predHuh
#check fun
  | 0 => none
  | n + 1 => some n
```


```anchorInfo predHuh
fun x =>
  match x with
  | 0 => none
  | n.succ => some n : Nat → Option Nat
```

この関数に対してLeanから実際に付けられる情報には、名前付き引数と {kw}`match` 式があることに注意してください。Leanの便利な構文の短縮形の多くは、裏ではより単純な構文に拡張されており、抽象化が漏れることもあります。

:::

:::paragraph

{kw}`def` を使った定義で引数を取るものは、関数式に置き換えることができます。例えば、引数を2倍にする関数は以下のように書けます：

```anchor doubleLambda
def double : Nat → Nat := fun
  | 0 => 0
  | k + 1 => double k + 2
```


When an anonymous function is very simple, like {anchorEvalStep incrSteps 0}`fun x => x + 1`, the syntax for creating the function can be fairly verbose.
In that particular example, six non-whitespace characters are used to introduce the function, and its body consists of only three non-whitespace characters.
For these simple cases, Lean provides a shorthand.
In an expression surrounded by parentheses, a centered dot character {anchorTerm incrSteps}`·` can stand for a parameter, and the expression inside the parentheses becomes the function's body.
That particular function can also be written {anchorEvalStep incrSteps 1}`(· + 1)`.
:::

:::paragraph

The centered dot always creates a function out of the _closest_ surrounding set of parentheses.
For instance, {anchorEvalStep funPair 0}`(· + 5, 3)` is a function that returns a pair of numbers, while {anchorEvalStep pairFun 0}`((· + 5), 3)` is a pair of a function and a number.
If multiple dots are used, then they become parameters from left to right:

```anchorEvalSteps twoDots
(· , ·) 1 2
===>
(1, ·) 2
===>
(1, 2)
```

Anonymous functions can be applied in precisely the same way as functions defined using {kw}`def` or {kw}`let`.
The command {anchor applyLambda}`#eval (fun x => x + x) 5` results in:

```anchorInfo applyLambda
10
```

while {anchor applyCdot}`#eval (· * 2) 5` results in:

```anchorInfo applyCdot
10
```

:::

# 名前空間
%%%
tag := "namespaces"
%%%

Leanの各名前は名前の集まりである_名前空間_（namespace）の中に存在します。名前は {lit}`.` を使って名前空間に配置されるので、{anchorName fragments}`List.map` は {lit}`List` 名前空間の {anchorName fragments}`map` という名前になります。名前空間が異なる名前同士は、たとえ同じ名前であっても衝突することはありません。つまり、{anchorName fragments}`List.map` と {anchorName fragments}`Array.map` は異なる名前です。名前空間は入れ子にすることができるので、{lit}`Project.Frontend.User.loginTime` は入れ子の名前空間 {lit}`Project.Frontend.User` 内の {lit}`loginTime` という名前になります。

:::paragraph
名前は名前空間内で直接定義することができます。例えば、{anchorName fragments}`double` という名前は {anchorName even}`Nat` 名前空間で定義することができます：

```anchor NatDouble
def Nat.double (x : Nat) : Nat := x + x
```

{anchorName even}`Nat` は型の名前でもあるので、ドット記法を使えば {anchorName even}`Nat` 型の式で {anchorName fragments}`Nat.double` を呼び出すことができる：

```anchor NatDoubleFour
#eval (4 : Nat).double
```

```anchorInfo NatDoubleFour
8
```

:::

:::paragraph

名前空間内で直接名前を定義するだけでなく、{kw}`namespace` コマンドと {kw}`end` コマンドを使用して一連の宣言を名前空間内に配置することができます。例えば、以下では名前空間 {lit}`NewNamespace` に {anchorName NewNamespace}`triple` と {anchorName NewNamespace}`quadruple` を定義しています：

```anchor NewNamespace
namespace NewNamespace
def triple (x : Nat) : Nat := 3 * x
def quadruple (x : Nat) : Nat := 2 * x + 2 * x
end NewNamespace
```

これらを参照するには、それらの名前に接頭辞 {lit}`NewNamespace.` を付けます：

```anchor tripleNamespace
#check NewNamespace.triple
```

```anchorInfo tripleNamespace
NewNamespace.triple (x : Nat) : Nat
```


```anchor quadrupleNamespace
#check NewNamespace.quadruple
```

```anchorInfo quadrupleNamespace
NewNamespace.quadruple (x : Nat) : Nat
```

:::

:::paragraph
Namespaces may be _opened_, which allows the names in them to be used without explicit qualification.
Writing {kw}`open` {lit}`MyNamespace `{kw}`in` before an expression causes the contents of {lit}`MyNamespace` to be available in the expression.
For example, {anchorName quadrupleOpenDef}`timesTwelve` uses both {anchorName quadrupleOpenDef}`quadruple` and {anchorName quadrupleOpenDef}`triple` after opening {anchorTerm NewNamespace}`NewNamespace`:

```anchor quadrupleOpenDef
def timesTwelve (x : Nat) :=
  open NewNamespace in
  quadruple (triple x)
```

:::

:::paragraph
Namespaces can also be opened prior to a command.
This allows all parts of the command to refer to the contents of the namespace, rather than just a single expression.
To do this, place the {kw}`open`﻿{lit}` ... `{kw}`in` prior to the command.

```anchor quadrupleNamespaceOpen
open NewNamespace in
#check quadruple
```

```anchorInfo quadrupleNamespaceOpen
NewNamespace.quadruple (x : Nat) : Nat
```

関数のシグネチャは、名前の完全な名前空間を示します。名前空間はさらに、ファイルの残りの部分_すべて_のコマンドのために開くこともできます。これを行うには {kw}`open` のトップレベルの使用法から {kw}`in` を省略するだけです。

:::

# {lit}`if let`
%%%
tag := "if-let"
%%%

:::paragraph
When consuming values that have a sum type, it is often the case that only a single constructor is of interest.
For example, given this type that represents a subset of Markdown inline elements:

```anchor Inline
inductive Inline : Type where
  | lineBreak
  | string : String → Inline
  | emph : Inline → Inline
  | strong : Inline → Inline
```

ここで文字列要素を認識してその内容を抽出する関数を書くことができます：

```anchor inlineStringHuhMatch
def Inline.string? (inline : Inline) : Option String :=
  match inline with
  | Inline.string s => some s
  | _ => none
```

:::

:::paragraph
この関数の本体部分は、{kw}`if` を {kw}`let` と一緒に使うことでも記述できます：

```anchor inlineStringHuh
def Inline.string? (inline : Inline) : Option String :=
  if let Inline.string s := inline then
    some s
  else none
```

これはパターンマッチの {kw}`let` 構文によく似ています。違いは、{kw}`else` の場合にフォールバックするようになるため、直和型で使用できる点です。文脈によっては、{kw}`match` の代わりに {kw}`if let` を使うとコードが読みやすくなることがあります。

:::

# 構造体の位置引数
%%%
tag := "positional-structure-arguments"
%%%

{ref "structures"}[「構造体」の節] では構造体の構築の仕方について2つの方法を紹介しました：
 1. The constructor can be called directly, as in {anchorTerm pointCtor}`Point.mk 1 2`.
 2. Brace notation can be used, as in {anchorTerm pointBraces}`{ x := 1, y := 2 }`.

In some contexts, it can be convenient to pass arguments positionally, rather than by name, but without naming the constructor directly.
For instance, defining a variety of similar structure types can help keep domain concepts separate, but the natural way to read the code may treat each of them as being essentially a tuple.
In these contexts, the arguments can be enclosed in angle brackets {lit}`⟨` and {lit}`⟩`.
A {anchorName pointBraces}`Point` can be written {anchorTerm pointPos}`⟨1, 2⟩`.
Be careful!
Even though they look like the less-than sign {lit}`<` and greater-than sign {lit}`>`, these brackets are different.
They can be input using {lit}`\<` and {lit}`\>`, respectively.

:::paragraph
Just as with the brace notation for named constructor arguments, this positional syntax can only be used in a context where Lean can determine the structure's type, either from a type annotation or from other type information in the program.
For instance, {anchorTerm pointPosEvalNoType}`#eval ⟨1, 2⟩` yields the following error:

```anchorError pointPosEvalNoType
Invalid `⟨...⟩` notation: The expected type of this term could not be determined
```

This error occurs because there is no type information available.
Adding an annotation, such as in {anchorTerm pointPosWithType}`#eval (⟨1, 2⟩ : Point)`, solves the problem:

```anchorInfo pointPosWithType
{ x := 1.000000, y := 2.000000 }
```

:::

# 文字列への内挿
%%%
tag := "string-interpolation"
%%%

:::paragraph
Leanでは、文字列の先頭に {kw}`s!` を付けると_内挿_が発動し、文字列内の波括弧に含まれる式がその値に置き換えられます。これはPythonの {python}`f` 文字列や、C#の {CSharp}`$` 接頭辞付き文字列に似ています。例えば、

```anchor interpolation
#eval s!"three fives is {NewNamespace.triple 5}"
```

は以下を出力します

```anchorInfo interpolation
"three fives is 15"
```

:::

:::paragraph
すべての式を文字列に内挿できるわけではありません。例えば、関数を内挿しようとするとエラーになります。

```anchor interpolationOops
#check s!"three fives is {NewNamespace.triple}"
```

yields the error

```anchorError interpolationOops
failed to synthesize instance of type class
  ToString (Nat → Nat)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

This is because there is no standard way to convert functions into strings.
Just as the compiler maintains a table that describes how to display the result of evaluating expressions of various types, it maintains a table that describes how to convert values of various types into strings.
The message {lit}`failed to synthesize instance` means that the Lean compiler didn't find an entry in this table for the given type.
The chapter on {ref "type-classes"}[type classes] describes this mechanism in more detail, including the means of adding new entries to the table.
:::
