module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.DependentTypes"

#doc (Manual) "添字族" =>
%%%
tag := "indexed-families"
file := "Indexed-Families"
%%%

多相的な帰納型は型引数を取ります。例えば、{moduleName}`List` はリストの要素の型を、{moduleName}`Except` は例外や値の型をそれぞれ決定する引数を取ります。これらの型引数は対象のデータ型のすべてのコンストラクタで共有され、_パラメータ_と呼ばれます。

しかし、帰納型の引数はすべてのコンストラクタで同じである必要はありません。コンストラクタの選択によって型への引数が変化するような帰納型は_添字族_（indexed family）と呼ばれ、変化する引数は_添字_（index）と呼ばれます。添字族における「hello world」的教材は、要素の型に加えてリストの長さを含むリスト型であり、慣習的に「ベクトル」と呼ばれています：

```anchor Vect
inductive Vect (α : Type u) : Nat → Type u where
   | nil : Vect α 0
   | cons : α → Vect α n → Vect α (n + 1)
```

The type of a vector of three {anchorName vect3}`String`s includes the fact that it contains three {anchorName vect3}`String`s:

```anchor vect3
example : Vect String 3 :=
  .cons "one" (.cons "two" (.cons "three" .nil))
```


関数宣言ではコロンの前にいくつかの引数を取り、定義全体で使用可能であることを示します。そしていくつかの引数はコロンの後ろに置き、この引数をパターンマッチの利用や関数ごとに定義できるようにしていることを示します。帰納的データ型でも同じ原理が働きます：引数 {anchorName Vect}`α` がデータ型宣言の先頭かつコロンより前に来ている場合、これはパラメータで {anchorName Vect}`Vect` 中のすべての定義の第一引数として提供されなければならないことを意味します。一方で、{anchorName Vect}`Nat` 引数はコロンの後ろにあり、これは変化する可能性のあるインデックスであることを示します。実際、{anchorName Vect}`nil` と {anchorName Vect}`cons` コンストラクタの宣言の中で {anchorName Vect}`Vect` が3回出現すると、それらすべてに一貫して {anchorName Vect}`α` が第一引数として指定されますが、第二引数はそれぞれ異なります。



{anchorName Vect}`nil` の宣言では、これが {anchorTerm Vect}`Vect α 0` 型のコンストラクタであることが示されています。これは、ちょうど {anchorTerm otherEx}`List String` が期待されているコンテキストにおいて {anchorTerm otherEx}`[1, 2, 3]` がエラーになるように、{anchorTerm nilNotLengthThree}`Vect String 3` 型が期待されているコンテキストで {anchorName nilNotLengthThree}`Vect.nil` を使うと型エラーになるということです。
```anchor nilNotLengthThree
example : Vect String 3 := Vect.nil
```
```anchorError nilNotLengthThree
Type mismatch
  Vect.nil
has type
  Vect ?m.3 0
but is expected to have type
  Vect String 3
```
The mismatch between {anchorTerm Vect}`0` and {anchorTerm nilNotLengthThree}`3` in this example plays exactly the same role as any other type mismatch, even though {anchorTerm Vect}`0` and {anchorTerm nilNotLengthThree}`3` are not themselves types.
The metavariable in the message can be ignored because its presence indicates that {anchorName otherEx}`Vect.nil` can have any element type.

Indexed families are called _families_ of types because different index values can make different constructors available for use.
In some sense, an indexed family is not a type; rather, it is a collection of related types, and the choice of index values also chooses a type from the collection.
Choosing the index {anchorTerm otherEx}`5` for {anchorName Vect}`Vect` means that only the constructor {anchorName Vect}`cons` is available, and choosing the index {anchorTerm Vect}`0` means that only {anchorName Vect}`nil` is available.

添字が不明である場合（例えば変数である等）、それが明らかになるまではどのコンストラクタも利用できません。長さとして {anchorName nilNotLengthN}`n` を用いると {anchorName otherEx}`Vect.nil` と {anchorName consNotLengthN}`Vect.cons` のどちらも使用できません。というのも {anchorName nilNotLengthN}`n` が {anchorTerm Vect}`0` と {anchorTerm Vect}`n + 1` のどちらにマッチする {anchorName Vect}`Nat` を表すのかを知るすべがないからです：
```anchor nilNotLengthN
example : Vect String n := Vect.nil
```
```anchorError nilNotLengthN
Type mismatch
  Vect.nil
has type
  Vect ?m.2 0
but is expected to have type
  Vect String n
```
```anchor consNotLengthN
example : Vect String n := Vect.cons "Hello" (Vect.cons "world" Vect.nil)
```
```anchorError consNotLengthN
Type mismatch
  Vect.cons "Hello" (Vect.cons "world" Vect.nil)
has type
  Vect String (0 + 1 + 1)
but is expected to have type
  Vect String n
```

型の一部でリストの長さを保持することはその型がより有益になることを意味します。例えば、{anchorName replicateStart}`Vect.replicate` は与えられた値のコピー回数をもとに {anchorName replicateStart}`Vect` を作る関数です。これを正確に表す型は以下のようになります：
```anchor replicateStart
def Vect.replicate (n : Nat) (x : α) : Vect α n := _
```
引数 {anchorName replicateStart}`n` が結果の長さとして現れています。アンダースコアによるプレースホルダに紐づいたメッセージでは現在のタスクが説明されています：
```anchorError replicateStart
don't know how to synthesize placeholder
context:
α : Type u_1
n : Nat
x : α
⊢ Vect α n
```

添字族を扱う際に、コンストラクタはLeanがそのコンストラクタの添字が期待される型の添字と一致することを確認できた場合にのみ適用可能です。しかし、どちらのコンストラクタも {anchorName replicateStart}`n` にマッチする添字を持っていません。{anchorName Vect}`nil` は {anchorName otherEx}`Nat.zero` に、{anchorName Vect}`cons` は {anchorName otherEx}`Nat.succ` にマッチします。型エラーの例のように、変数 {anchorName Vect}`n` は関数に引数として渡される {anchorName Vect}`Nat` によってこのどちらかを表す可能性があります。そこで解決策としてパターンマッチを使用してありうる両方のケースを考慮することができます：
```anchor replicateMatchOne
def Vect.replicate (n : Nat) (x : α) : Vect α n :=
  match n with
  | 0 => _
  | k + 1 => _
```
{anchorName replicateStart}`n` は期待される型に含まれるため、{anchorName replicateStart}`n` のパターンマッチによってマッチする2つのケースでの期待される型が_絞り込まれます_。1つ目のアンダースコアでは、期待される型は {lit}`Vect α 0` になります：
```anchorError replicateMatchOne
don't know how to synthesize placeholder
context:
α : Type u_1
n : Nat
x : α
⊢ Vect α 0
```
2つ目のアンダースコアでは {lit}`Vect α (k + 1)` になります：
```anchorError replicateMatchTwo
don't know how to synthesize placeholder
context:
α : Type u_1
n : Nat
x : α
k : Nat
⊢ Vect α (k + 1)
```
パターンマッチが値の構造を解明することに加えてプログラムの型を絞り込む場合、これは_依存パターンマッチ_（dependent pattern matching）と呼ばれます。

精練された型ではコンストラクタを適用することができます。1つ目のアンダースコアでは {anchorName otherEx}`Vect.nil` が、2つ目では {anchorName consNotLengthN}`Vect.cons` がそれぞれマッチします：
```anchor replicateMatchFour
def Vect.replicate (n : Nat) (x : α) : Vect α n :=
  match n with
  | 0 => .nil
  | k + 1 => .cons _ _
```
{anchorName replicateMatchFour}`.cons` の中にある1つ目のアンダースコアは {anchorName replicateMatchFour}`α` 型でなければなりません。ここで利用可能な {anchorName replicateMatchFour}`α` は存在しており、まさに {anchorName replicateMatchFour}`x` のことです：
```anchorError replicateMatchFour
don't know how to synthesize placeholder
context:
α : Type u_1
n : Nat
x : α
k : Nat
⊢ α
```
2つ目のアンダースコアは {lit}`Vect α k` であるべきであり、これは {anchorName replicate}`replicate` を再帰的に呼び出すことで生成できます：
```anchorError replicateMatchFive
don't know how to synthesize placeholder
context:
α : Type u_1
n : Nat
x : α
k : Nat
⊢ Vect α k
```
以下が {anchorName replicate}`replicate` の最終的な定義です：

```anchor replicate
def Vect.replicate (n : Nat) (x : α) : Vect α n :=
  match n with
  | 0 => .nil
  | k + 1 => .cons x (replicate k x)
```

関数を書く間の支援に加えて、{anchorName replicate}`Vect.replicate` の情報に富んだ型によってクライアントコードはソースコードを読まなくても多くの予期しない関数である可能性を除外することができます。リスト用にした {anchorName listReplicate}`replicate` では、間違った長さのリストを生成する可能性があります：

```anchor listReplicate
def List.replicate (n : Nat) (x : α) : List α :=
  match n with
  | 0 => []
  | k + 1 => x :: x :: replicate k x
```
しかし、このミスは {anchorName replicateOops}`Vect.replicate` では型エラーになります：
```anchor replicateOops
def Vect.replicate (n : Nat) (x : α) : Vect α n :=
  match n with
  | 0 => .nil
  | k + 1 => .cons x (.cons x (replicate k x))
```
```anchorError replicateOops
Application type mismatch: The argument
  cons x (replicate k x)
has type
  Vect α (k + 1)
but is expected to have type
  Vect α k
in the application
  cons x (cons x (replicate k x))
```


{anchorName otherEx}`List.zip` は2つのリストに対して、1つ目のリストの最初の要素と2つ目のリストの最初の要素をペアに、1つ目のリストの2番目の要素と2つ目のリストの2番目の要素をペアに、という具合に結合していく関数です。{anchorName otherEx}`List.zip` はオレゴン州の3つの最高峰とデンマークの3つの最高峰をペアにすることができます：
```anchorTerm zip1
["Mount Hood",
 "Mount Jefferson",
 "South Sister"].zip ["Møllehøj", "Yding Skovhøj", "Ejer Bavnehøj"]
```
結果は3つのペアを含むリストです：
```anchorTerm zip1
[("Mount Hood", "Møllehøj"),
 ("Mount Jefferson", "Yding Skovhøj"),
 ("South Sister", "Ejer Bavnehøj")]
```
リストの長さが異なる場合にどうすればいいかはやや不明確です。多くの言語のように、Leanは長い方のリストの余分な要素を無視する実装を選んでいます。例えば、オレゴン州の5つの最高峰の高度とデンマークの3つの最高峰の高度を組み合わせると3つのペアができます。具体的には：
```anchorTerm zip2
[3428.8, 3201, 3158.5, 3075, 3064].zip [170.86, 170.77, 170.35]
```
は以下に評価されます。
```anchorTerm zip2
[(3428.8, 170.86), (3201, 170.77), (3158.5, 170.35)]
```

このアプローチでは必ず答えが得られる点が便利である一方、意図せず長さの異なるリストを渡した際に情報が捨てられてしまう危険性があります。F#は別のアプローチをとっています：以下の {lit}`fsi` セッションで見られるように、F#での {fsharp}`List.zip` では長さが異なる場合は例外を投げます：
```fsharp
> List.zip [3428.8; 3201.0; 3158.5; 3075.0; 3064.0] [170.86; 170.77; 170.35];;
```
```fsharpError
System.ArgumentException: The lists had different lengths.
list2 is 2 elements shorter than list1 (Parameter 'list2')
   at Microsoft.FSharp.Core.DetailedExceptions.invalidArgDifferentListLength[?](String arg1, String arg2, Int32 diff) in /builddir/build/BUILD/dotnet-v3.1.424-SDK/src/fsharp.3ef6f0b514198c0bfa6c2c09fefe41a740b024d5/src/fsharp/FSharp.Core/local.fs:line 24
   at Microsoft.FSharp.Primitives.Basics.List.zipToFreshConsTail[a,b](FSharpList`1 cons, FSharpList`1 xs1, FSharpList`1 xs2) in /builddir/build/BUILD/dotnet-v3.1.424-SDK/src/fsharp.3ef6f0b514198c0bfa6c2c09fefe41a740b024d5/src/fsharp/FSharp.Core/local.fs:line 918
   at Microsoft.FSharp.Primitives.Basics.List.zip[T1,T2](FSharpList`1 xs1, FSharpList`1 xs2) in /builddir/build/BUILD/dotnet-v3.1.424-SDK/src/fsharp.3ef6f0b514198c0bfa6c2c09fefe41a740b024d5/src/fsharp/FSharp.Core/local.fs:line 929
   at Microsoft.FSharp.Collections.ListModule.Zip[T1,T2](FSharpList`1 list1, FSharpList`1 list2) in /builddir/build/BUILD/dotnet-v3.1.424-SDK/src/fsharp.3ef6f0b514198c0bfa6c2c09fefe41a740b024d5/src/fsharp/FSharp.Core/list.fs:line 466
   at <StartupCode$FSI_0006>.$FSI_0006.main@()
Stopped due to error
```
これによって誤って情報が破棄される事態を避けられますが、その代わりにプログラムをクラッシュさせてしまうことにはそれなりの困難が伴います。Leanにおいて {anchorName otherEx}`Option` や {anchorName otherEx}`Except` モナドを使うような同じアプローチをすると安全性に見合わない負担が発生します。

:::paragraph
しかし {anchorName Vect}`Vect` を使えば、両方の引数が同じ長さであることを要求する型を持つバージョンの {anchorName VectZip}`zip` を書くことができます：

```anchor VectZip
def Vect.zip : Vect α n → Vect β n → Vect (α × β) n
  | .nil, .nil => .nil
  | .cons x xs, .cons y ys => .cons (x, y) (zip xs ys)
```

This definition only has patterns for the cases where either both arguments are {anchorName otherEx}`Vect.nil` or both arguments are {anchorName consNotLengthN}`Vect.cons`, and Lean accepts the definition without a “missing cases” error like the one that results from a similar definition for {anchorName otherEx}`List`:
```anchor zipMissing
def List.zip : List α → List β → List (α × β)
  | [], [] => []
  | x :: xs, y :: ys => (x, y) :: zip xs ys
```
```anchorError zipMissing
Missing cases:
[], (List.cons _ _)
(List.cons _ _), []
```
:::

This is because the constructor used in the first pattern, {anchorName Vect}`nil` or {anchorName Vect}`cons`, _refines_ the type checker's knowledge about the length {anchorName VectZip}`n`.
When the first pattern is {anchorName Vect}`nil`, the type checker can additionally determine that the length was {anchorTerm VectZipLen}`0`, so the only possible choice for the second pattern is {anchorName Vect}`nil`.
Similarly, when the first pattern is {anchorName Vect}`cons`, the type checker can determine that the length was {anchorTerm VectZipLen}`k+1` for some {anchorName VectZipLen}`Nat` {anchorName VectZipLen}`k`, so the only possible choice for the second pattern is {anchorName Vect}`cons`.
Indeed, adding a case that uses {anchorName Vect}`nil` and {anchorName Vect}`cons` together is a type error, because the lengths don't match:
```anchor zipExtraCons
def Vect.zip : Vect α n → Vect β n → Vect (α × β) n
  | .nil, .nil => .nil
  | .nil, .cons y ys => .nil
  | .cons x xs, .cons y ys => .cons (x, y) (zip xs ys)
```
```anchorError zipExtraCons
Type mismatch
  Vect.cons y ys
has type
  Vect ?m.10 (?m.16 + 1)
but is expected to have type
  Vect β 0
```
{anchorName VectZipLen}`n` を明示的な引数にすることで、長さについての詳細化をより見やすくすることができます：

```anchor VectZipLen
def Vect.zip : (n : Nat) → Vect α n → Vect β n → Vect (α × β) n
  | 0, .nil, .nil => .nil
  | k + 1, .cons x xs, .cons y ys => .cons (x, y) (zip k xs ys)
```

# 演習問題
%%%
tag := "indexed-families-exercises"
%%%


依存型を使ったプログラミングの感覚をつかむには、この節の演習問題は非常に重要です。各演習問題において、コードを試しながら、型チェッカがどのミスを捉え、どのミスを捉えられないかを試行錯誤してみてください。これはエラーメッセージに対する感覚を養う良い方法でもあります。

 * オレゴン州の3つの最高峰とデンマークの3つの最高峰を組み合わせたときに {anchorName VectZip}`Vect.zip` が正しい答えを出すかダブルチェックしてください。{anchorName Vect}`Vect` には {anchorName otherEx}`List` のような糖衣構文がないので、まず {anchorTerm exerciseDefs}`oregonianPeaks : Vect String 3` と {anchorTerm exerciseDefs}`danishPeaks : Vect String 3` を定義しておくと便利でしょう。

 * {anchorTerm exerciseDefs}`(α → β) → Vect α n → Vect β n` 型を持つ {anchorName exerciseDefs}`Vect.map` 関数を定義してください。

 * {anchorName Vect}`Vect` の各要素を結合する際に関数を適用する関数 {anchorName exerciseDefs}`Vect.zipWith` を定義してください。これは {anchorTerm exerciseDefs}`(α → β → γ) → Vect α n → Vect β n → Vect γ n` 型になるべきです。

 * 要素がペアである {anchorName Vect}`Vect` を {anchorName Vect}`Vect` のペアに分割する関数 {anchorName exerciseDefs}`Vect.unzip` を定義してください。これは {anchorTerm exerciseDefs}`Vect (α × β) n → Vect α n × Vect β n` 型になるべきです。

 * Define a function {anchorName exerciseDefs}`Vect.push` that adds an entry to the _end_ of a {anchorName Vect}`Vect`. Its type should be {anchorTerm exerciseDefs}`Vect α n → α → Vect α (n + 1)` and {anchorTerm snocSnowy}`#eval Vect.push (.cons "snowy" .nil) "peaks"` should yield {anchorInfo snocSnowy}`Vect.cons "snowy" (Vect.cons "peaks" (Vect.nil))`.

 * {anchorName Vect}`Vect` の順序を逆にする関数 {anchorName exerciseDefs}`Vect.reverse` を書いてください。

 * Define a function {anchorName exerciseDefs}`Vect.drop` with the following type: {anchorTerm exerciseDefs}`(n : Nat) → Vect α (k + n) → Vect α k`.
   Verify that it works by checking that {anchorTerm ejerBavnehoej}`#eval danishPeaks.drop 2` yields {anchorInfo ejerBavnehoej}`Vect.cons "Ejer Bavnehøj" (Vect.nil)`.

 * 型 {anchorTerm take}`(n : Nat) → Vect α (k + n) → Vect α n` で {anchorName Vect}`Vect` の先頭から {anchorName take}`n` 個の要素を返すの関数 {anchorName take}`Vect.take` を定義してください。例をあげて動作することを確認もしてください。
