module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Classes"

set_option pp.rawOnError true

#doc (Manual) "正の整数" =>
%%%
tag := "positive-numbers"
file := "Positive-Numbers"
%%%

数値を扱うプログラムの中には、正の整数だけが意味を持つものもあります。例えば、コンパイラとインタプリタは通常、ソースコードの位置に対して1つの行番号と列番号によるインデックスを使用します。また、空でないリストのみを表すデータ型では、長さが0であると言ってくることはありません。このようなケースに対して自然数に依存して数値が0でないことをいちいちチェックしてコードを汚くしてしまうよりも、正の数だけを表すデータ型を設計する方が便利です。

One way to represent positive numbers is very similar to {anchorTerm chapterIntro}`Nat`, except with {anchorTerm Pos}`one` as the base case instead of {anchorTerm Nat.zero}`zero`:

```anchor Pos
inductive Pos : Type where
  | one : Pos
  | succ : Pos → Pos
```
このデータ型で意図した値の集合を正しく表すことができますが、使い勝手はあまりよくありません。例えば、数値リテラルを使おうとするとエラーになります：
```anchor sevenOops
def seven : Pos := 7
```
```anchorError sevenOops
failed to synthesize instance of type class
  OfNat Pos 7
numerals are polymorphic in Lean, but the numeral `7` cannot be used in a context where the expected type is
  Pos
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
上記の代わりにコンストラクタを直接使わなければなりません：
```anchor seven
def seven : Pos :=
  Pos.succ (Pos.succ (Pos.succ (Pos.succ (Pos.succ (Pos.succ Pos.one)))))
```

同じように、足し算と掛け算も簡単には使えません：
```anchor fourteenOops
def fourteen : Pos := seven + seven
```
```anchorError fourteenOops
failed to synthesize instance of type class
  HAdd Pos Pos ?m.3

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
```anchor fortyNineOops
def fortyNine : Pos := seven * seven
```
```anchorError fortyNineOops
failed to synthesize instance of type class
  HMul Pos Pos ?m.3

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

Each of these error messages begins with {lit}`failed to synthesize`.
This indicates that the error is due to an overloaded operation that has not been implemented, and it describes the type class that must be implemented.

# クラスとインスタンス
%%%
tag := "classes-and-instances"
%%%

A type class consists of a name, some parameters, and a collection of {deftech}_methods_.
The parameters describe the types for which overloadable operations are being defined, and the methods are the names and type signatures of the overloadable operations.
Once again, there is a terminology clash with object-oriented languages.
In object-oriented programming, a method is essentially a function that is connected to a particular object in memory, with special access to the object's private state.
Objects are interacted with via their methods.
In Lean, the term “method” refers to an operation that has been declared to be overloadable, with no special connection to objects or values or private fields.

足し算をオーバーロードする1つの方法は、足し算メソッド {anchorName Plus}`plus` を備えた {anchorName Plus}`Plus` という型クラスを定義することです。ひとたび {anchorTerm chapterIntro}`Nat` に対する {anchorTerm Plus}`Plus` のインスタンスが定義されると、 {anchorName plusNatFiveThree}`Plus.plus` を使って2つの {anchorTerm chapterIntro}`Nat` を足すことができるようになります：
```anchor plusNatFiveThree
#eval Plus.plus 5 3
```
```anchorInfo plusNatFiveThree
8
```
他の型についてもインスタンスを追加していくことたびに、{anchorName plusNatFiveThree}`Plus.plus` の引数に取れる型が増えていきます。

In the following type class declaration, {anchorName Plus}`Plus` is the name of the class, {anchorTerm Plus}`α : Type` is the only argument, and {anchorTerm Plus}`plus : α → α → α` is the only method:

```anchor Plus
class Plus (α : Type) where
  plus : α → α → α
```
この宣言は、型クラス {anchorName Plus}`Plus` が存在し、型 {anchorName Plus}`α` に対して演算をオーバーロードすることを意味しています。特に、2つの {anchorName Plus}`α` を受け取って {anchorName Plus}`α` を返す {anchorName Plus}`plus` という演算が1つだけ存在します。

Type classes are first class, just as types are first class.
In particular, a type class is another kind of type.
The type of {anchorTerm PlusType}`Plus` is {anchorTerm PlusType}`Type → Type`, because it takes a type as an argument ({anchorName Plus}`α`) and results in a new type that describes the overloading of {anchorName Plus}`Plus`'s operation for {anchorName Plus}`α`.


{anchorName PlusNat}`plus` を特定の型にオーバーロードするには以下のようにインスタンスを書く必要があります：

```anchor PlusNat
instance : Plus Nat where
  plus := Nat.add
```
{anchorTerm PlusNat}`instance` の後のコロンは、{anchorTerm PlusNat}`Plus Nat` が実際に型であることを示しています。クラス {anchorName Plus}`Plus` の各メソッドには {anchorTerm PlusNat}`:=` を使って値を代入します。今回の場合、メソッドは {anchorName PlusNat}`plus` だけです。

デフォルトでは、各クラスのメソッドは型クラスと同じ名前の名前空間に定義されます。名前空間を {anchorTerm openPlus}`open` することで、利用者がメソッドの前にクラス名を入力する必要がなくなるため便利です。{kw}`open` コマンドの中で使われている括弧は、名前空間から指定された名前にのみアクセスできるようにすることを示します：

```anchor openPlus
open Plus (plus)
```
```anchor plusNatFiveThreeAgain
#eval plus 5 3
```
```anchorInfo plusNatFiveThreeAgain
8
```

{anchorName PlusPos}`Pos` の足し算の関数と {anchorTerm PlusPos}`Plus Pos` のインスタンスを定義することで、 {anchorName PlusPos}`plus` を使って {anchorTerm chapterIntro}`Nat` の値に対してだけでなく、{anchorName PlusPos}`Pos` の値に対しても足し算をすることができます：

```anchor PlusPos
def Pos.plus : Pos → Pos → Pos
  | Pos.one, k => Pos.succ k
  | Pos.succ n, k => Pos.succ (n.plus k)

instance : Plus Pos where
  plus := Pos.plus

def fourteen : Pos := plus seven seven
```

Because there is not yet an instance of {anchorTerm PlusFloat}`Plus Float`, attempting to add two floating-point numbers with {anchorName plusFloatFail}`plus` fails with a familiar message:
```anchor plusFloatFail
#eval plus 5.2 917.25861
```
```anchorError plusFloatFail
failed to synthesize instance of type class
  Plus Float

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
これらのエラーはLeanが指定された型クラスのインスタンスを見つけられなかったことを意味します。

# オーバーロードされた足し算
%%%
tag := "overloaded-addition"
%%%

Lean's built-in addition operator is syntactic sugar for a type class called {anchorName chapterIntro}`HAdd`, which flexibly allows the arguments to addition to have different types.
{anchorName chapterIntro}`HAdd` is short for _heterogeneous addition_.
For example, an {anchorName chapterIntro}`HAdd` instance can be written to allow a {anchorName chapterIntro}`Nat` to be added to a {anchorName fiveZeros}`Float`, resulting in a new {anchorName fiveZeros}`Float`.
When a programmer writes {anchorTerm plusDesugar}`x + y`, it is interpreted as meaning {anchorTerm plusDesugar}`HAdd.hAdd x y`.

{anchorName chapterIntro}`HAdd` の汎用性の全貌の理解は {ref "out-params"}[この章の別の節] で説明する機能を学んでからになりますが、そこまで要求せずに、引数の型を混在させない {anchorName AddPos}`Add` というより単純な型クラスも存在します。Leanのライブラリは両方の引数が同じ型である {anchorName chapterIntro}`HAdd` のインスタンスを検索した時に {anchorName AddPos}`Add` のインスタンスが選ばれるように設定されています。

{anchorTerm AddPos}`Add Pos` のインスタンスを定義することで、{anchorTerm AddPos}`Pos` の値を通常の足し算の記法で使うことができるようになります：

```anchor AddPos
instance : Add Pos where
  add := Pos.plus
```
```anchor betterFourteen
def fourteen : Pos := seven + seven
```

# 文字列への変換
%%%
tag := "conversion-to-strings"
%%%

便利な組み込みのクラスとして他には {anchorName UglyToStringPos}`ToString` というものがあります。{anchorName UglyToStringPos}`ToString` のインスタンスは、与えられた型の値を文字列に変換する標準的な方法を提供します。例えば、{anchorName UglyToStringPos}`ToString` のインスタンスは文字列中に値を内挿する場合に使用され、 {ref "running-a-program"}[{anchorName readFile}`IO` の説明の最初] で使用されている {anchorName printlnType}`IO.println` 関数が値をどのように表示するかを決定します。

For example, one way to convert a {anchorName Pos}`Pos` into a {anchorName readFile}`String` is to reveal its inner structure.
The function {anchorName posToStringStructure}`posToString` takes a {anchorName posToStringStructure}`Bool` that determines whether to parenthesize uses of {anchorName posToStringStructure}`Pos.succ`, which should be {anchorName CoeBoolProp}`true` in the initial call to the function and {anchorName posToStringStructure}`false` in all recursive calls.

```anchor posToStringStructure
def posToString (atTop : Bool) (p : Pos) : String :=
  let paren s := if atTop then s else "(" ++ s ++ ")"
  match p with
  | Pos.one => "Pos.one"
  | Pos.succ n => paren s!"Pos.succ {posToString false n}"
```
この関数を {anchorName UglyToStringPos}`ToString` のインスタンスに使うと以下のようになります：

```anchor UglyToStringPos
instance : ToString Pos where
  toString := posToString true
```
こうすることでいささか過剰ですが、有益な出力が得られます：
```anchor sevenLong
#eval s!"There are {seven}"
```
```anchorInfo sevenLong
"There are Pos.succ (Pos.succ (Pos.succ (Pos.succ (Pos.succ (Pos.succ Pos.one)))))"
```

On the other hand, every positive number has a corresponding {anchorTerm chapterIntro}`Nat`.
Converting it to a {anchorTerm chapterIntro}`Nat` and then using the {anchorTerm chapterIntro}`ToString Nat` instance (that is, the overloading of {anchorName UglyToStringPos}`ToString` for {anchorTerm chapterIntro}`Nat`) is a quick way to generate much shorter output:

```anchor posToNat
def Pos.toNat : Pos → Nat
  | Pos.one => 1
  | Pos.succ n => n.toNat + 1
```
```anchor PosToStringNat
instance : ToString Pos where
  toString x := toString (x.toNat)
```
```anchor sevenShort
#eval s!"There are {seven}"
```
```anchorInfo sevenShort
"There are 7"
```
When more than one instance is defined, the most recent takes precedence.
Additionally, if a type has a {anchorName UglyToStringPos}`ToString` instance, then it can be used to display the result of {kw}`#eval` so {anchorTerm sevenEvalStr}`#eval seven` outputs {anchorInfo sevenEvalStr}`7`.

# オーバーロードされた掛け算
%%%
tag := "overloaded-multiplication"
%%%

For multiplication, there is a type class called {anchorName MulPPoint}`HMul` that allows mixed argument types, just like {anchorName chapterIntro}`HAdd`.
Just as {anchorTerm plusDesugar}`x + y` is interpreted as {anchorTerm plusDesugar}[`HAdd.hAdd x y`], {anchorTerm timesDesugar}`x * y` is interpreted as {anchorTerm timesDesugar}`HMul.hMul x y`.
For the common case of multiplication of two arguments with the same type, a {anchorName PosMul}`Mul` instance suffices.

{anchorTerm PosMul}`Mul` のインスタンスを定義することで通常の掛け算の構文を {anchorName PosMul}`Pos` に対して使うことができます：

```anchor PosMul
def Pos.mul : Pos → Pos → Pos
  | Pos.one, k => k
  | Pos.succ n, k => n.mul k + k

instance : Mul Pos where
  mul := Pos.mul
```
インスタンスのおかげで、掛け算は意図通りに実行されます：
```anchor muls
#eval [seven * Pos.one,
       seven * seven,
       Pos.succ Pos.one * seven]
```
```anchorInfo muls
[7, 49, 14]
```

# 数値リテラル
%%%
tag := "literal-numbers"
%%%

It is quite inconvenient to write out a sequence of constructors for positive numbers.
One way to work around the problem would be to provide a function to convert a {anchorTerm chapterIntro}`Nat` into a {anchorName Pos}`Pos`.
However, this approach has downsides.
First off, because {anchorName PosMul}`Pos` cannot represent {anchorTerm nats}`0`, the resulting function would either convert a {anchorTerm chapterIntro}`Nat` to a bigger number, or it would return {anchorTerm PosStuff}`Option Pos`.
Neither is particularly convenient for users.
Secondly, the need to call the function explicitly would make programs that use positive numbers much less convenient to write than programs that use {anchorTerm chapterIntro}`Nat`.
Having a trade-off between precise types and convenient APIs means that the precise types become less useful.

There are three type classes that are used to overload numeric literals: {anchorName Zero}`Zero`, {anchorName One}`One`, and {anchorName OfNat}`OfNat`.
Because many types have values that are naturally written with {anchorTerm nats}`0`, the {anchorName Zero}`Zero` class allow these specific values to be overridden.
It is defined as follows:

```anchor Zero
class Zero (α : Type) where
  zero : α
```
Because {anchorTerm nats}`0` is not a positive number, there should be no instance of {anchorTerm PosStuff}`Zero Pos`.

Similarly, many types have values that are naturally written with {anchorTerm nats}`1`.
The {anchorName One}`One` class allows these to be overridden:
```anchor One
class One (α : Type) where
  one : α
```
An instance of {anchorTerm OnePos}`One Pos` makes perfect sense:
```anchor OnePos
instance : One Pos where
  one := Pos.one
```
With this instance, {anchorTerm onePos}`1` can be used for {anchorTerm OnePos}`Pos.one`:
```anchor onePos
#eval (1 : Pos)
```
```anchorInfo onePos
1
```

Leanでは、自然数のリテラルは {anchorName OfNat}`OfNat` という型クラスを使って解釈されます：

```anchor OfNat
class OfNat (α : Type) (_ : Nat) where
  ofNat : α
```
この型クラスは2つの引数を取ります： {anchorTerm OfNat}`α` は自然数をオーバーロードする型であり、無名の {anchorTerm chapterIntro}`Nat` 引数は実際にプログラムで利用する際に遭遇する数値リテラルです。そして {anchorName OfNat}`ofNat` メソッドが数値リテラルの値として使用されます。このクラスには {anchorTerm chapterIntro}`Nat` 引数が含まれるため、その数値が対象の型において意味を持つものに対してのインスタンスのみを定義することが可能になります。

{anchorTerm OfNat}`OfNat` demonstrates that the arguments to type classes do not need to be types.
Because types in Lean are first-class participants in the language that can be passed as arguments to functions and given definitions with {kw}`def` and {kw}`abbrev`, there is no barrier that prevents non-type arguments in positions where a less-flexible language could not permit them.
This flexibility allows overloaded operations to be provided for particular values as well as particular types.
Additionally, it allows the Lean standard library to arrange for there to be a {anchorTerm ListSumZ}`Zero α` instance whenever there's an {anchorTerm ListSum}`OfNat α 0` instance, and vice versa.
Similarly, an instance of {anchorTerm OneExamples}`One α` implies an instance of {anchorTerm OneExamples}`OfNat α 1`, just as an instance of {anchorTerm OneExamples}`OfNat α 1` implies an instance of {anchorTerm OneExamples}`One α`.

A sum type that represents natural numbers less than four can be defined as follows:

```anchor LT4
inductive LT4 where
  | zero
  | one
  | two
  | three
```
この型に対して_どんな_数値リテラルでも使えるようにするのは意味がありませんが、4未満の数に限れば明らかに意味があります：

```anchor LT4ofNat
instance : OfNat LT4 0 where
  ofNat := LT4.zero

instance : OfNat LT4 1 where
  ofNat := LT4.one

instance : OfNat LT4 2 where
  ofNat := LT4.two

instance : OfNat LT4 3 where
  ofNat := LT4.three
```
このインスタンスによって、以下の例が機能します：
```anchor LT4three
#eval (3 : LT4)
```
```anchorInfo LT4three
LT4.three
```
```anchor LT4zero
#eval (0 : LT4)
```
```anchorInfo LT4zero
LT4.zero
```
一方で範囲外のリテラルはちゃんと不許可となります：
```anchor LT4four
#eval (4 : LT4)
```
```anchorError LT4four
failed to synthesize instance of type class
  OfNat LT4 4
numerals are polymorphic in Lean, but the numeral `4` cannot be used in a context where the expected type is
  LT4
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

{anchorName PosMul}`Pos` の場合、{anchorTerm OfNat}`OfNat`インスタンスは {anchorName PosStuff}`Nat.zero` 以外の_すべての_ {anchorTerm chapterIntro}`Nat` に対して動作する必要があります。別の言い方をすると、すべての自然数 {anchorTerm posrec}`n` に対して、インスタンスは {anchorTerm posrec}`n + 1` に対して動作する必要があります。{anchorTerm posrec}`α` のような名前が自動的に関数の暗黙の引数になり、Leanがそれを埋めてくれるように、インスタンスも自動的に暗黙の引数を取ることができます。このインスタンスでは、引数 {anchorTerm OfNatPos}`n` は任意の {anchorTerm chapterIntro}`Nat` を表し、インスタンスは1つ大きい {anchorTerm chapterIntro}`Nat` に対して定義されます：

```anchor OfNatPos
instance : OfNat Pos (n + 1) where
  ofNat :=
    let rec natPlusOne : Nat → Pos
      | 0 => Pos.one
      | k + 1 => Pos.succ (natPlusOne k)
    natPlusOne n
```
Because {anchorTerm OfNatPos}`n` stands for a {anchorTerm chapterIntro}`Nat` that's one less than what the user wrote, the helper function {anchorName OfNatPos}`natPlusOne` returns a {anchorName OfNatPos}`Pos` that's one greater than its argument.
This makes it possible to use natural number literals for positive numbers, but not for zero:

```anchor eight
def eight : Pos := 8
```
```anchor zeroBad
def zero : Pos := 0
```
```anchorError zeroBad
failed to synthesize instance of type class
  OfNat Pos 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Pos
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

# 演習問題
%%%
tag := "positive-numbers-exercises"
%%%

## 別の表現
%%%
tag := "positive-numbers-another-representation"
%%%

正の整数を表す別の方法として、{anchorTerm chapterIntro}`Nat` の対応する値の次の値を表すというものもあります。{anchorName PosStuff}`Pos` の定義を {anchorTerm chapterIntro}`Nat` を含む {anchorName AltPos}`succ` という名前のコンストラクタを持つ構造体に置き換えると以下のようになります：

```anchor AltPos
structure Pos where
  succ ::
  pred : Nat
```
このバージョンの {anchorName AltPos}`Pos` を便利にするために {moduleName}`Add` ・{moduleName}`Mul` ・{anchorName UglyToStringPos}`ToString` ・{moduleName}`OfNat` を定義してください。

## 偶数
%%%
tag := "even-numbers-ex"
%%%

偶数のみを表すデータ型を定義してください。またそれを便利に使えるように {moduleName}`Add` ・{moduleName}`Mul` ・{anchorName UglyToStringPos}`ToString` を定義してください。{moduleName}`OfNat` は{ref "tc-polymorphism"}[次の節]で紹介する機能を必要とします。

## HTTPリクエスト
%%%
tag := "http-request-ex"
%%%

HTTPリクエストはURIとHTTPバージョンとともに、{lit}`GET` や {lit}`POST` などのHTTPメソッドの識別子から始まります。HTTPメソッドのうち興味深いサブセットについてそれを表す帰納型と、HTTPレスポンスを表す構造体を定義してください。レスポンスには {anchorName UglyToStringPos}`ToString` インスタンスを持たせ、デバッグできるようにしてください。型クラスを使用して各HTTPメソッドに異なる {moduleName}`IO` アクションを関連付け、{moduleName}`IO` アクションで各メソッドを呼び出して結果を表示するテストハーネスを書いてください。
