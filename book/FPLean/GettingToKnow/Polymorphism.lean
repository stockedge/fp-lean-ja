module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

example_module Examples.Intro

set_option verso.exampleProject "../examples"

set_option verso.exampleModule "Examples.Intro"

#doc (Manual) "多相性" =>
%%%
tag := "polymorphism"
file := "Polymorphism"
%%%

ほとんどの言語と同じように、Leanの型も引数を取ることができます。例えば、{anchorTerm fragments}`List Nat` 型は自然数のリストを意味し、{anchorTerm fragments}`List String` 型は文字列のリストを、{anchorTerm fragments}`List (List Point)` 型は点のリストのリストを意味します。これはC#やJavaのような言語における型の書き方である {CSharp}`List<Nat>` 、{CSharp}`List<String>` 、{CSharp}`List<List<Point>>` に非常に似ています。Leanが関数に引数を渡すときにスペースを使うように、型に引数を渡すときにもスペースを使います。

関数型プログラミングでは、_多相性_（polymorphism）という用語は通常、引数に型をとるデータ型や定義を指します。これはスーパークラスのふるまいをオーバーライドするサブクラスのことを多相性とするオブジェクト指向プログラミングのコミュニティとは異なる点です。本書では、「多相性」は常に最初の意味を指します。これらの型引数はデータ型や定義で使用することができ、引数の名前をほかの型に置き換えることで、同じデータ型や定義を任意の型で使用できるようになります。

:::paragraph
{anchorName Point}`Point` 構造体は {anchorName Point}`x` と {anchorName Point}`y` フィールドの両方が {anchorName Point}`Float` 型である必要があります。しかし、点は各座標の表現に特化している必要はありません。{anchorName Point}`Point` の多相バージョン {anchorName PPoint}`PPoint` は、型を引数として受け取り、その型を両方のフィールドに使用することができます：

```anchor PPoint
structure PPoint (α : Type) where
  x : α
  y : α
```

:::

Just as a function definition's arguments are written immediately after the name being defined, a structure's arguments are written immediately after the structure's name.
It is customary to use Greek letters to name type arguments in Lean when no more specific name suggests itself.
{anchorTerm PPoint}`Type` is a type that describes other types, so {anchorName Nat}`Nat`, {anchorTerm fragments}`List String`, and {anchorTerm fragments}`PPoint Int` all have type {anchorTerm PPoint}`Type`.

:::paragraph
{anchorName fragments}`List` 型のように、{anchorName PPoint}`PPoint` も引数に特定の型を指定することで使用できます：

```anchor natPoint
def natOrigin : PPoint Nat :=
  { x := Nat.zero, y := Nat.zero }
```

この例では、両方のフィールドが {anchorName natPoint}`Nat` であることが期待されます。関数が引数の変数を引数の値に置き換えて呼び出されるのと同じように、{anchorName PPoint}`PPoint` に {anchorName fragments}`Nat` 型を引数として与えると、引数名 {anchorName PPoint}`α` が引数の型 {anchorName fragments}`Nat` に置き換えられることでフィールド {anchorName PPoint}`x` と {anchorName PPoint}`y` が {anchorName fragments}`Nat` 型を持つ構造体が生成されます。型はLeanでは普通の式であるため、（ {anchorName PPoint}`PPoint` 型のような）多相型に引数を渡すときに特別な構文は必要ありません。
:::

:::paragraph
Definitions may also take types as arguments, which makes them polymorphic.
The function {anchorName replaceX}`replaceX` replaces the {anchorName replaceX}`x` field of a {anchorName replaceX}`PPoint` with a new value.
In order to allow {anchorName replaceX}`replaceX` to work with _any_ polymorphic point, it must be polymorphic itself.
This is achieved by having its first argument be the type of the point's fields, with later arguments referring back to the first argument's name.

```anchor replaceX
def replaceX (α : Type) (point : PPoint α) (newX : α) : PPoint α :=
  { point with x := newX }
```

言い換えると、引数 {anchorName replaceX}`point` と {anchorName replaceX}`newX` の型が {anchorName replaceX}`α` を参照している場合、それらは_最初の引数として提供されたいずれかの型_を参照していることになります。これは、関数の引数名が関数内に現れたときに、提供された値を参照する方法と似ています。
:::

:::paragraph

この事実は {anchorName replaceX}`replaceX` の型をチェックし、次に {anchorTerm replaceXNatOriginFiveT}`replaceX Nat` の型をチェックすることで確認できます。

```anchorTerm replaceXT
#check (replaceX)
```

```anchorInfo replaceXT
replaceX : (α : Type) → PPoint α → α → PPoint α
```

この関数型には最初の引数の_名前_が含まれ、その後に続く引数ではこの名前を参照します。関数適用の値が関数本体の引数名を提供された引数の値に置き換えることで導出されるのと同じように、関数適用の型は、引数名を関数の戻り値の型で与えられる値に置き換えることで導かれます。最初の引数に {anchorName replaceXNatT}`Nat` を指定すると、残りの型に含まれるすべての {anchorName replaceX}`α` が {anchorName replaceXNatT}`Nat` に置き換えられます：

```anchorTerm replaceXNatT
#check replaceX Nat
```

```anchorInfo replaceXNatT
replaceX Nat : PPoint Nat → Nat → PPoint Nat
```

Because the remaining arguments are not explicitly named, no further substitution occurs as more arguments are provided:

```anchorTerm replaceXNatOriginT
#check replaceX Nat natOrigin
```

```anchorInfo replaceXNatOriginT
replaceX Nat natOrigin : Nat → PPoint Nat
```

```anchorTerm replaceXNatOriginFiveT
#check replaceX Nat natOrigin 5
```

```anchorInfo replaceXNatOriginFiveT
replaceX Nat natOrigin 5 : PPoint Nat
```

:::

:::paragraph
関数適用の式全体の型が引数に型を渡すことによって決定されるという事実は、その式を評価する機能には関係がありません。

```anchorTerm replaceXNatOriginFiveV
#eval replaceX Nat natOrigin 5
```

```anchorInfo replaceXNatOriginFiveV
{ x := 5, y := 0 }
```

:::

:::paragraph
多相関数は名前付きの型引数を取り、その後の引数の型が当該の引数の名前を参照することで機能します。しかし、型引数について名前を付けられたことによる特別なことは何もありません。例えば正負の符号を表すデータ型が与えられたとします：

```anchor Sign
inductive Sign where
  | pos
  | neg
```

:::

:::paragraph
ここで引数が符号である関数を書くことができます。もし引数が正なら、この関数は {anchorName posOrNegThree}`Nat` を返し、負なら {anchorName posOrNegThree}`Int` を返します：

```anchor posOrNegThree
def posOrNegThree (s : Sign) :
    match s with | Sign.pos => Nat | Sign.neg => Int :=
  match s with
  | Sign.pos => (3 : Nat)
  | Sign.neg => (-3 : Int)
```

型は第一級であり、Leanの言語として通常のルールで計算することができるため、データ型に対するパターンマッチで計算することができます。Leanがこの関数をチェックするとき、関数本体の {kw}`match` 式がデータ型の {kw}`match` 式に対応することを利用して、{anchorName Sign}`pos` の場合は {anchorName posOrNegThree}`Nat` を、{anchorName Sign}`neg` の場合は {anchorName posOrNegThree}`Int` を期待される型にします。

:::

:::paragraph
Applying {anchorName posOrNegThree}`posOrNegThree` to {anchorName Sign}`pos` results in the argument name {anchorName posOrNegThree}`s` in both the body of the function and its return type being replaced by {anchorName Sign}`pos`.
Evaluation can occur both in the expression and its type:

```anchorEvalSteps posOrNegThreePos
(posOrNegThree Sign.pos :
 match Sign.pos with | Sign.pos => Nat | Sign.neg => Int)
===>
((match Sign.pos with
  | Sign.pos => (3 : Nat)
  | Sign.neg => (-3 : Int)) :
 match Sign.pos with | Sign.pos => Nat | Sign.neg => Int)
===>
((3 : Nat) : Nat)
===>
3
```

:::

# 連結リスト
%%%
tag := "linked-lists"
%%%

:::paragraph
Leanの標準ライブラリには、{anchorName fragments}`List` と呼ばれる標準的な連結リストのデータ型と、それをより便利に使うための特別な構文が含まれています。リストを記述するには角括弧を使います。例えば10未満の素数が格納されたリストは次のように書くことができます：

```anchor primesUnder10
def primesUnder10 : List Nat := [2, 3, 5, 7]
```

:::

:::paragraph
この裏側では、{anchorName List}`List` は帰納的データ型として次のような感じで定義されています：

```anchor List
inductive List (α : Type) where
  | nil : List α
  | cons : α → List α → List α
```

The actual definition in the standard library is slightly different, because it uses features that have not yet been presented, but it is substantially similar.
This definition says that {anchorName List}`List` takes a single type as its argument, just as {anchorName PPoint}`PPoint` did.
This type is the type of the entries stored in the list.
According to the constructors, a {anchorTerm List}`List α` can be built with either {anchorName List}`nil` or {anchorName List}`cons`.
The constructor {anchorName List}`nil` represents empty lists and the constructor {anchorName List}`cons` is used for non-empty lists.
The first argument to {anchorName List}`cons` is the head of the list, and the second argument is its tail.
A list that contains $`n` entries contains $`n` {anchorName List}`cons` constructors, the last of which has {anchorName List}`nil` as its tail.

:::

:::paragraph
{anchorName primesUnder10}`primesUnder10` の例は、{anchorName List}`List` のコンストラクタを直接使うことでより明示的に書くことができます。

```anchor explicitPrimesUnder10
def explicitPrimesUnder10 : List Nat :=
  List.cons 2 (List.cons 3 (List.cons 5 (List.cons 7 List.nil)))
```

これら2つの定義は完全に等価ですが、{anchorName explicitPrimesUnder10}`explicitPrimesUnder10` よりも {anchorName primesUnder10}`primesUnder10` の方がはるかに読みやすいでしょう。
:::

:::paragraph
Functions that consume {anchorName List}`List`s can be defined in much the same way as functions that consume {anchorName Nat}`Nat`s.
Indeed, one way to think of a linked list is as a {anchorName Nat}`Nat` that has an extra data field dangling off each {anchorName Nat}`succ` constructor.
From this point of view, computing the length of a list is the process of replacing each {anchorName List}`cons` with a {anchorName Nat}`succ` and the final {anchorName List}`nil` with a {anchorName Nat}`zero`.
Just as {anchorName replaceX}`replaceX` took the type of the fields of the point as an argument, {anchorName length1EvalSummary}`length` takes the type of the list's entries.
For example, if the list contains strings, then the first argument is {anchorName length1EvalSummary}`String`: {anchorEvalStep length1EvalSummary 0}`length String ["Sourdough", "bread"]`.
It should compute like this:

```anchorEvalSteps length1EvalSummary
length String ["Sourdough", "bread"]
===>
length String (List.cons "Sourdough" (List.cons "bread" List.nil))
===>
Nat.succ (length String (List.cons "bread" List.nil))
===>
Nat.succ (Nat.succ (length String List.nil))
===>
Nat.succ (Nat.succ Nat.zero)
===>
2
```

:::

:::paragraph

{anchorName length1}`length` の定義は多相的であり（リストの要素の型を引数にとるため）、また再帰的です（自分自身を参照するため）。一般的に、関数はデータの形に従います：再帰的なデータ型は再帰的な関数を導き、多相的なデータ型は多相的な関数を導きます。

```anchor length1
def length (α : Type) (xs : List α) : Nat :=
  match xs with
  | List.nil => Nat.zero
  | List.cons y ys => Nat.succ (length α ys)
```

:::

{lit}`xs` や {lit}`ys` といった名前は、未知の値のリストを表すために慣例的に使用されます。名前の中の {lit}`s` は複数形であることを示すため、「x s(エックスス)」や「y s(ワイス)」ではなく、「エクセズ(exes)」や「ワイズ(whys)」と発音されます。

:::paragraph
リスト上の関数を読みやすくするために、{anchorTerm length2}`[]` という括弧記法を使って {anchorName List}`nil` に対してパターンマッチを行うことができ、{anchorName List}`cons` の代わりに {anchorTerm length2}`::` という中置記法を使うことができます。

```anchor length2
def length (α : Type) (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | y :: ys => Nat.succ (length α ys)
```

:::

# 暗黙の引数
%%%
tag := "implicit-parameters"
%%%

:::paragraph
Both {anchorName replaceX}`replaceX` and {anchorName length1}`length` are somewhat bureaucratic to use, because the type argument is typically uniquely determined by the later values.
Indeed, in most languages, the compiler is perfectly capable of determining type arguments on its own, and only occasionally needs help from users.
This is also the case in Lean.
Arguments can be declared _implicit_ by wrapping them in curly braces instead of parentheses when defining a function.
For example, a version of {anchorName replaceXImp}`replaceX` with an implicit type argument looks like this:

```anchor replaceXImp
def replaceX {α : Type} (point : PPoint α) (newX : α) : PPoint α :=
  { point with x := newX }
```

この関数は {anchorName replaceXImpNat}`natOrigin` に用いる際に {anchorName NatDoubleFour}`Nat` を明示的に渡すことなく使えます、なぜならLeanは後の引数から {anchorName replaceXImp}`α` の値を_推測_することができるからです：

```anchor replaceXImpNat
#eval replaceX natOrigin 5
```

```anchorInfo replaceXImpNat
{ x := 5, y := 0 }
```

:::

:::paragraph

同様に、{anchorName lengthImp}`length` も暗黙的に要素の型を取るように再定義できます：

```anchor lengthImp
def length {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | y :: ys => Nat.succ (length ys)
```

この {anchorName lengthImp}`length` 関数は {anchorName lengthImpPrimes}`primesUnder10` に直接適用できます：

```anchor lengthImpPrimes
#eval length primesUnder10
```

```anchorInfo lengthImpPrimes
4
```

:::

:::paragraph
標準ライブラリにて、この関数は {anchorName lengthExpNat}`List.length` と呼ばれています。つまり、構造体フィールドへのアクセスに使われるドット構文がリストの長さを求めるのにも使えるということです：

```anchor lengthDotPrimes
#eval primesUnder10.length
```

```anchorInfo lengthDotPrimes
4
```

:::

:::paragraph
Just as C# and Java require type arguments to be provided explicitly from time to time, Lean is not always capable of finding implicit arguments.
In these cases, they can be provided using their names.
For example, a version of {anchorName lengthExpNat}`List.length` that only works for lists of integers can be specified by setting {anchorTerm lengthExpNat}`α` to {anchorName lengthExpNat}`Int`:

```anchor lengthExpNat
#check List.length (α := Int)
```

```anchorInfo lengthExpNat
List.length : List Int → Nat
```

:::

# その他の組み込みのデータ型
%%%
tag := "more-built-in-types"
%%%

In addition to lists, Lean's standard library contains a number of other structures and inductive datatypes that can be used in a variety of contexts.

## {lit}`Option`
%%%
tag := "Option"
%%%
すべてのリストに先頭の要素があるとは限りません。空のリストも存在します。データのコレクションに対する操作においては探しているものが見つけられないことが多々あります。例えば、リストの先頭の要素を見つける関数は、該当する要素を見つけられないかもしれません。そのため、先頭の要素がないことを知らせる方法が必要です。

多くの言語には、値がないことを表す {CSharp}`null` という値があります。既存の型に特別な {CSharp}`null` 値を持たせる代わりに、Leanでは {anchorName Option}`Option` と呼ばれる何かしらの型に値がないことを示すものを合わせた型が提供されています。例えば、nullを許容する {anchorName fragments}`Int` は {anchorTerm nullOne}`Option Int` で、nullを許容する文字列のリストは {anchorTerm fragments}`Option (List String)` 型で表現されます。nullの許容を表すために新しい型を導入するということは、型システムが {CSharp}`null` のチェックを忘れえないことを意味します。なぜなら {anchorTerm nullOne}`Option Int` は {anchorName nullOne}`Int` が期待されるコンテキストで使うことができないからです。

:::paragraph
{anchorName Option}`Option` には {anchorName Option}`some` と {anchorName Option}`none` という2つのコンストラクタがあり、それぞれベースとなる型の非null版とnull版を表します。非null版のコンストラクタ {anchorName Option}`some` にはベースとなる値が格納され、{anchorName Option}`none` には引数は渡されません：

```anchor Option
inductive Option (α : Type) : Type where
  | none : Option α
  | some (val : α) : Option α
```

:::

The {anchorName Option}`Option` type is very similar to nullable types in languages like C# and Kotlin, but it is not identical.
In these languages, if a type (say, {CSharp}`Boolean`) always refers to actual values of the type ({CSharp}`true` and {CSharp}`false`), the type {CSharp}`Boolean?` or {CSharp}`Nullable<Boolean>` additionally admits the {CSharp}`null` value.
Tracking this in the type system is very useful: the type checker and other tooling can help programmers remember to check for {CSharp}`null`, and APIs that explicitly describe nullability through type signatures are more informative than ones that don't.
However, these nullable types differ from Lean's {anchorName Option}`Option` in one very important way, which is that they don't allow multiple layers of optionality.
{anchorTerm nullThree}`Option (Option Int)` can be constructed with {anchorTerm nullOne}`none`, {anchorTerm nullTwo}`some none`, or {anchorTerm nullThree}`some (some 360)`.
Kotlin, on the other hand, treats {Kotlin}`T??` as being equivalent to {Kotlin}`T?`.
This subtle difference is rarely relevant in practice, but it can matter from time to time.

:::paragraph
リストの先頭の要素を探すには、もし存在するなら {anchorName headHuh}`List.head?` を使用します。はてなマークは名前の一部であり、C#やKotlinでnull可能な型を示すためにはてなマークを使用することとは無関係です。{anchorName headHuh}`List.head?` の定義では、リストの後続を表すためにアンダースコアが使われています。この場合、アンダースコアはあらゆるものにマッチしますが、マッチしたデータを参照する変数を導入することはできません。名前の代わりにアンダースコアを使うことで、読者に入力の一部が無視されることを明確に伝えることができます。

```anchor headHuh
def List.head? {α : Type} (xs : List α) : Option α :=
  match xs with
  | [] => none
  | y :: _ => some y
```

:::

A Lean naming convention is to define operations that might fail in groups using the suffixes {lit}`?` for a version that returns an {anchorName Option}`Option`, {lit}`!` for a version that crashes when provided with invalid input, and {lit}`D` for a version that returns a default value when the operation would otherwise fail.
Following this pattern, {anchorName fragments}`List.head` requires the caller to provide mathematical evidence that the list is not empty, {anchorName fragments}`List.head?` returns an {anchorName Option}`Option`, {anchorName fragments}`List.head!` crashes the program when passed an empty list, and {anchorName fragments}`List.headD` takes a default value to return in case the list is empty.
The question mark and exclamation mark are part of the name, not special syntax, as Lean's naming rules are more liberal than many languages.

:::paragraph

{anchorName fragments}`head?` は {lit}`List` 名前空間で定義されているため、アクセサ記法を使うことができます：

```anchor headSome
#eval primesUnder10.head?
```

```anchorInfo headSome
some 2
```

しかし、これを空リストで試そうとすると、以下の2つのエラーを出します：

```anchor headNoneBad
#eval [].head?
```

```anchorError headNoneBad
don't know how to synthesize implicit argument `α`
  @List.nil ?m.3
context:
⊢ Type ?u.71462
```

```anchorError headNoneBad
don't know how to synthesize implicit argument `α`
  @_root_.List.head? ?m.3 []
context:
⊢ Type ?u.71462
```

:::

:::paragraph
This is because Lean was unable to fully determine the expression's type.
In particular, it could neither find the implicit type argument to {anchorName fragments}`List.head?`, nor the implicit type argument to {anchorName fragments}`List.nil`.
In Lean's output, {lit}`?m.XYZ` represents a part of a program that could not be inferred.
These unknown parts are called _metavariables_, and they occur in some error messages.
In order to evaluate an expression, Lean needs to be able to find its type, and the type was unavailable because the empty list does not have any entries from which the type can be found.
Explicitly providing a type allows Lean to proceed:

```anchor headNone
#eval [].head? (α := Int)
```

```anchorInfo headNone
none
```

この型は型注釈で与えることも可能です：

```anchor headNoneTwo
#eval ([] : List Int).head?
```

```anchorInfo headNoneTwo
none
```

The error messages provide a useful clue.
Both messages use the _same_ metavariable to describe the missing implicit argument, which means that Lean has determined that the two missing pieces will share a solution, even though it was unable to determine the actual value of the solution.

:::

## {lit}`Prod`
%%%
tag := "prod"
%%%

{anchorName Prod}`Prod` 構造体は「Product」の略で、2つの値を結合する一般的な方法です。例えば、{anchorTerm fragments}`Prod Nat String` は {anchorName fragments}`Nat` と {anchorName fragments}`String` を含みます。つまり、{anchorTerm natPoint}`PPoint Nat` は {anchorTerm fragments}`Prod Nat Nat` に置き換えることができます。{anchorName fragments}`Prod` はC#のタプル、Kotlinの {Kotlin}`Pair` 型と {Kotlin}`Triple` 型、C++の {cpp}`tuple` によく似ています。実用に際しては、{anchorName Point}`Point` のような単純な場合であってももっぱら独自の構造体を定義することが最善です。というのもこのような固有の用語によってコードが読みやすくなるからです。さらに、構造体型を定義することで、異なるドメイン概念に異なる型を割り当て、それらが混在することを防ぐことでより多くのエラーを検出できます。

一方、新しい型を定義するオーバーヘッドに見合わないケースもあります。加えて、いくつかのライブラリは「ペア」以上の具体的な概念がないほど十分汎用的です。そして最後に、標準ライブラリには様々な便利関数が含まれており、組み込みのペア型をより簡単に扱うことができます。

:::paragraph
The structure {anchorName Prod}`Prod` is defined with two type arguments:

```anchor Prod
structure Prod (α : Type) (β : Type) : Type where
  fst : α
  snd : β
```

:::

:::paragraph
リストは頻繁に使われるため、読みやすくなる特別な構文があります。同じ理由で、積の型とコンストラクタも特別な構文を持っています。{anchorTerm ProdSugar}`Prod α β` 型は通常 {anchorTerm ProdSugar}`α × β` と表記されます。これは集合のデカルト積の通常の表記を反映したものです。同様に、ペアを表す通常の数学的記法が {anchorName ProdSugar}`Prod` でも利用できます。つまり、以下のように書く代わりに：

```anchor fivesStruct
def fives : String × Int := { fst := "five", snd := 5 }
```

次のように書けます:

```anchor fives
def fives : String × Int := ("five", 5)
```

:::

:::paragraph

どちらの記法も右結合です。つまり、以下の定義は等価です:

```anchor sevens
def sevens : String × Int × Nat := ("VII", 7, 4 + 3)
```

```anchor sevensNested
def sevens : String × (Int × Nat) := ("VII", (7, 4 + 3))
```

In other words, all products of more than two types, and their corresponding constructors, are actually nested products and nested pairs behind the scenes.

:::


## {anchorName Sum}`Sum`
%%%
tag := "Sum"
%%%

{anchorName Sum}`Sum` データ型は、2つの異なる型の値を選択できるようにする汎用的な方法です。例えば、{anchorTerm fragments}`Sum String Int` は {anchorName fragments}`String` か {anchorName fragments}`Int` のどちらかです。{anchorName Prod}`Prod` と同様に、{anchorName Sum}`Sum` は非常に汎用的なコードを書く時や、ドメイン固有の型が無いような非常に小さなコードで使用するか、標準ライブラリに便利な関数があるときに使用します。たいていの場合、カスタムの帰納型を使用する方が読みやすく、保守性も高くなります。

:::paragraph
{anchorTerm Sumαβ}`Sum α β` 型の値は、コンストラクタ {anchorName Sum}`inl` を {anchorName Sum}`α` 型の値に適用したものか、コンストラクタ {anchorName Sum}`inr` を {anchorName Sum}`β` 型の値に適用したかのどちらかです：

```anchor Sum
inductive Sum (α : Type) (β : Type) : Type where
  | inl : α → Sum α β
  | inr : β → Sum α β
```

これらの名前はそれぞれ「左埋め込み(left injection)」と「右埋め込み(right injection)」の略です。{anchorName Prod}`Prod` にデカルト積の記法が使われるように、{anchorName SumSugar}`Sum` には「丸で囲んだプラス」記法が使われ、{anchorTerm SumSugar}`Sum α β` は {anchorTerm SumSugar}`α ⊕ β` とも書き表されます。{anchorName FakeSum}`Sum.inl` と {anchorName FakeSum}`Sum.inr` には特別な構文はありません。

:::

:::paragraph
As an example, if pet names can either be dog names or cat names, then a type for them can be introduced as a sum of strings:

```anchor PetName
def PetName : Type := String ⊕ String
```

実際のプログラムでは通常、このような目的のためには情報量の多いコンストラクタ名でカスタムの帰納的データ型を定義する方がよいでしょう。ここでは犬の名前には {anchorName animals}`Sum.inl` を、猫の名前には {anchorName animals}`Sum.inr` を使用します。これらのコンストラクタを使用して、動物の名前のリストを書くことができます：

```anchor animals
def animals : List PetName :=
  [Sum.inl "Spot", Sum.inr "Tiger", Sum.inl "Fifi",
   Sum.inl "Rex", Sum.inr "Floof"]
```

:::

:::paragraph
2つのコンストラクタを区別するために、パターンマッチを使うことができます。例えば、動物の名前のリストに含まれる犬の数（つまり、{anchorName howManyDogs}`Sum.inl` コンストラクタの数）を数える関数は次のようになります：

```anchor howManyDogs
def howManyDogs (pets : List PetName) : Nat :=
  match pets with
  | [] => 0
  | Sum.inl _ :: morePets => howManyDogs morePets + 1
  | Sum.inr _ :: morePets => howManyDogs morePets
```

Function calls are evaluated before infix operators, so {anchorTerm howManyDogsAdd}`howManyDogs morePets + 1` is the same as {anchorTerm howManyDogsAdd}`(howManyDogs morePets) + 1`.
As expected, {anchor dogCount}`#eval howManyDogs animals` yields {anchorInfo dogCount}`3`.
:::

## {anchorName Unit}`Unit`
%%%
tag := "Unit"
%%%

:::paragraph
{anchorName Unit}`Unit` は {anchorName Unit}`unit` と呼ばれる引数のないコンストラクタを1つだけもつ型です。つまり、引数のないコンストラクタを適用した単一の値のみを記述します。{anchorName Unit}`Unit` は以下のように定義されます：

```anchor Unit
inductive Unit : Type where
  | unit : Unit
```

:::

:::paragraph
単体では {anchorName Unit}`Unit` は特に役に立ちません。しかし、多相なプログラムでは、足りないデータのプレースホルダとして使用することができます。例えば、以下の帰納的データ型は算術式を表します：

```anchor ArithExpr
inductive ArithExpr (ann : Type) : Type where
  | int : ann → Int → ArithExpr ann
  | plus : ann → ArithExpr ann → ArithExpr ann → ArithExpr ann
  | minus : ann → ArithExpr ann → ArithExpr ann → ArithExpr ann
  | times : ann → ArithExpr ann → ArithExpr ann → ArithExpr ann
```

型引数の {anchorName ArithExpr}`ann` は注釈を表し、各コンストラクタは注釈されています。パースされた結果の式はソース中の位置を注釈しているかもしれないため、{anchorTerm ArithExprEx}`ArithExpr SourcePos` の戻り値の型はパーサがそれぞれの部分式に {anchorName ArithExprEx}`SourcePos` を置くことを保証します。しかし、パーサから来ない式はソース中の位置を持たないため、その型は {anchorTerm ArithExprEx}`ArithExpr Unit` となります。

:::

Additionally, because all Lean functions have arguments, zero-argument functions in other languages can be represented as functions that take a {anchorName ArithExprEx}`Unit` argument.
In a return position, the {anchorName ArithExprEx}`Unit` type is similar to {CSharp}`void` in languages derived from C.
In the C family, a function that returns {CSharp}`void` will return control to its caller, but it will not return any interesting value.
By being an intentionally uninteresting value, {anchorName ArithExprEx}`Unit` allows this to be expressed without requiring a special-purpose {CSharp}`void` feature in the type system.
Unit's constructor can be written as empty parentheses: {anchorTerm unitParens}`() : Unit`.

## {lit}`Empty`
%%%
tag := "Empty"
%%%

{anchorName fragments}`Empty` データ型はコンストラクタを一切持ちません。よってこれは到達不可能なコードを意味します。なぜなら、どんな関数呼び出しの列も {anchorName fragments}`Empty` 型の値で終了することは無いからです。

{anchorName fragments}`Empty` は {anchorName fragments}`Unit` ほど頻繁には使われません。しかし、特殊なコンテキストでは役に立ちます。多くの多相データ型では、すべてのコンストラクタですべての型引数を使用するわけではありません。たとえば、{anchorName animals}`Sum.inl` と {anchorName animals}`Sum.inr` はそれぞれ {anchorName fragments}`Sum` の型引数を1つしか使用しません。{anchorName fragments}`Empty` を {anchorName fragments}`Sum` の型引数の1つとして使用することで、プログラムの特定の時点でコンストラクタの1つを除外することができます。これにより、追加の制限があるコンテキストでジェネリックなコードを使用することができます。

## 名前について: 和(Sum)、積(Product)、単位(Unit)
%%%
tag := "sum-products-units"
%%%

Generally speaking, types that offer multiple constructors are called _sum types_, while types whose single constructor takes multiple arguments are called {deftech}_product types_.
These terms are related to sums and products used in ordinary arithmetic.
The relationship is easiest to see when the types involved contain a finite number of values.
If {anchorName SumProd}`α` and {anchorName SumProd}`β` are types that contain $`n` and $`k` distinct values, respectively, then {anchorTerm SumProd}`α ⊕ β` contains $`n + k` distinct values and {anchorTerm SumProd}`α × β` contains $`n \times k` distinct values.
For instance, {anchorName fragments}`Bool` has two values: {anchorName BoolNames}`true` and {anchorName BoolNames}`false`, and {anchorName Unit}`Unit` has one value: {anchorName BooloUnit}`Unit.unit`.
The product {anchorTerm fragments}`Bool × Unit` has the two values {anchorTerm BoolxUnit}`(true, Unit.unit)` and {anchorTerm BoolxUnit}`(false, Unit.unit)`, and the sum {anchorTerm fragments}`Bool ⊕ Unit` has the three values {anchorTerm BooloUnit}`Sum.inl true`, {anchorTerm BooloUnit}`Sum.inl false`, and {anchorTerm BooloUnit}`Sum.inr Unit.unit`.
Similarly, $`2 \times 1 = 2`, and $`2 + 1 = 3`.

# 見るかもしれないメッセージ
%%%
tag := "polymorphism-messages"
%%%

:::paragraph
すべての定義可能な構造体や帰納型が {anchorTerm Prod}`Type` 型を持つわけではありません。特に、コンストラクタが引数として任意の型を取る場合、帰納型は異なる型を持たなければなりません。これらのエラーは通常、「宇宙レベル」について述べています。例えば、この帰納型について：

```anchor TypeInType
inductive MyType : Type where
  | ctor : (α : Type) → α → MyType
```

Leanは以下のエラーを出します：

```anchorError TypeInType
Invalid universe level in constructor `MyType.ctor`: Parameter `α` has type
  Type
at universe level
  2
which is not less than or equal to the inductive type's resulting universe level
  1
```

後の章では、なぜそうなるか、どのように定義を修正すればうまくいくのかを説明します。今の時点では、型をコンストラクタの引数ではなく、帰納型全体の引数にしてみてください。
:::

:::paragraph
同様に、コンストラクタの引数が定義されているデータ型を引数とする関数である場合、その定義は却下されます。例えば以下の定義について：

```anchor Positivity
inductive MyType : Type where
  | ctor : (MyType → Int) → MyType
```

このようなメッセージが出力されます：

```anchorError Positivity
(kernel) arg #1 of 'MyType.ctor' has a non positive occurrence of the datatypes being declared
```

技術的な理由から、このようなデータ型を許可すると、Leanの内部論理が損なわれる可能性があり、定理証明として使用するのに適さなくなります。
:::

:::paragraph
Recursive functions that take two parameters should not match against the pair, but rather match each parameter independently.
Otherwise, the mechanism in Lean that checks whether recursive calls are made on smaller values is unable to see the connection between the input value and the argument in the recursive call.
For example, this function that determines whether two lists have the same length is rejected:

```anchor sameLengthPair
def sameLength (xs : List α) (ys : List β) : Bool :=
  match (xs, ys) with
  | ([], []) => true
  | (x :: xs', y :: ys') => sameLength xs' ys'
  | _ => false
```

The error message is:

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
1) 1760:28-46  ?  ?
Please use `termination_by` to specify a decreasing measure.
```

The problem can be fixed through nested pattern matching:

```anchor sameLengthOk1
def sameLength (xs : List α) (ys : List β) : Bool :=
  match xs with
  | [] =>
    match ys with
    | [] => true
    | _ => false
  | x :: xs' =>
    match ys with
    | y :: ys' => sameLength xs' ys'
    | _ => false
```

{ref "simultaneous-matching"}[Simultaneous matching], described in the next section, is another way to solve the problem that is often more elegant.
:::

:::paragraph
帰納的な型の引数を忘れると、混乱を招くメッセージになることもあります。例えば、{anchorTerm MissingTypeArg}`ctor` の型の {anchorName MissingTypeArg}`MyType` に引数 {anchorName MissingTypeArg}`α` が渡されていない場合です：

```anchor MissingTypeArg
inductive MyType (α : Type) : Type where
  | ctor : α → MyType
```

Leanはこれに対して以下のエラーを返します:

```anchorError MissingTypeArg
type expected, got
  (MyType : Type → Type)
```

このエラーメッセージは {anchorName MissingTypeArg}`MyType` の型は {anchorTerm MissingTypeArgT}`Type → Type` であり、型そのものを記述していないと言っています。{anchorName MissingTypeArg}`MyType` が実際の正真正銘の型になるためには、引数を必要とします。

:::

:::paragraph
定義の型シグネチャなど、ほかのコンテキストで型引数が省略された場合にも、同じメッセージが表示されることがあります：

```anchor MyTypeDef
inductive MyType (α : Type) : Type where
  | ctor : α → MyType α
```

```anchor MissingTypeArg2
def ofFive : MyType := ctor 5
```

```anchorError MissingTypeArg2
type expected, got
  (MyType : Type → Type)
```

:::

:::paragraph
Evaluating expressions that use polymorphic types may trigger a situation in which Lean is incapable of displaying a value.
The {anchorTerm evalAxe}`#eval` command evaluates the provided expression, using the expression's type to determine how to display the result.
For some types, such as functions, this process fails, but Lean is perfectly capable of automatically generating display code for most other types.
There is no need, for example, to provide Lean with any specific display code for {anchorName WoodSplittingTool}`WoodSplittingTool`:
```anchor WoodSplittingTool
inductive WoodSplittingTool where
  | axe
  | maul
  | froe
```
```anchor evalAxe
#eval WoodSplittingTool.axe
```
```anchorInfo evalAxe
WoodSplittingTool.axe
```
There are limits to the automation that Lean uses here, however.
{anchorName allTools}`allTools` is a list of all three tools:
```anchor allTools
def allTools : List WoodSplittingTool := [
  WoodSplittingTool.axe,
  WoodSplittingTool.maul,
  WoodSplittingTool.froe
]
```
Evaluating it leads to an error:
```anchor evalAllTools
#eval allTools
```
```anchorError evalAllTools
Could not synthesize a `ToExpr`, `Repr`, or `ToString` instance for type
  List WoodSplittingTool
```
This is because Lean attempts to use code from a built-in table to display a list, but this code demands that display code for {anchorName WoodSplittingTool}`WoodSplittingTool` already exists.
This error can be worked around by instructing Lean to generate this display code when a datatype is defined, instead of at the last moment as part of {anchorTerm evalAllTools}`#eval`, by adding {anchorTerm Firewood}`deriving Repr` to its definition:
```anchor Firewood
inductive Firewood where
  | birch
  | pine
  | beech
deriving Repr
```
Evaluating a list of {anchorName Firewood}`Firewood` succeeds:
```anchor allFirewood
def allFirewood : List Firewood := [
  Firewood.birch,
  Firewood.pine,
  Firewood.beech
]
```
```anchor evalAllFirewood
#eval allFirewood
```
```anchorInfo evalAllFirewood
[Firewood.birch, Firewood.pine, Firewood.beech]
```
:::

# 演習問題
%%%
tag := "polymorphism-exercises"
%%%

 * リストの最後の要素を探す関数を書いてください。これは {anchorName fragments}`Option` を返すべきです。
 * Write a function that finds the first entry in a list that satisfies a given predicate. Start the definition with {anchorTerm List.findFirst?Ex}`def List.findFirst? {α : Type} (xs : List α) (predicate : α → Bool) : Option α := …`.
 * Write a function {anchorName Prod.switchEx}`Prod.switch` that switches the two fields in a pair for each other. Start the definition with {anchor Prod.switchEx}`def Prod.switch {α β : Type} (pair : α × β) : β × α := …`.
 * カスタムのデータ型を使って {anchorName PetName}`PetName` の例を書き換えて、{anchorName Sum}`Sum` のバージョンを比較してください。
 * Write a function {anchorName zipEx}`zip` that combines two lists into a list of pairs. The resulting list should be as long as the shortest input list. Start the definition with {anchor zipEx}`def zip {α β : Type} (xs : List α) (ys : List β) : List (α × β) := …`.
 * Write a polymorphic function {anchorName takeOne}`take` that returns the first $`n` entries in a list, where $`n` is a {anchorName fragments}`Nat`. If the list contains fewer than $`n` entries, then the resulting list should be the entire input list. {anchorTerm takeThree}`#eval take 3 ["bolete", "oyster"]` should yield {anchorInfo takeThree}`["bolete", "oyster"]`, and {anchor takeOne}`#eval take 1 ["bolete", "oyster"]` should yield {anchorInfo takeOne}`["bolete"]`.
 * 型と算術の間の類似を使って、直積を直和に分配する関数を書いてください。言い換えると、この型は {anchorTerm distr}`α × (β ⊕ γ) → (α × β) ⊕ (α × γ)` になります。
 * 型と算術の間の類似を使って、2倍が和になる関数を書いてください。言い換えると、この方は {anchorTerm distr}`Bool × α → α ⊕ α` になります。
