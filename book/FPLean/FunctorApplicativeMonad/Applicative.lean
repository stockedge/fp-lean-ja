module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.FunctorApplicativeMonad"

#doc (Manual) "アプリカティブ関手" =>
%%%
tag := "applicative"
file := "Applicative-Functors"
%%%

An _applicative functor_ is a functor that has two additional operations available: {anchorName ApplicativeOption}`pure` and {anchorName ApplicativeOption}`seq`.
{anchorName ApplicativeOption}`pure` is the same operator used in {anchorName ApplicativeLaws}`Monad`, because {anchorName ApplicativeLaws}`Monad` in fact inherits from {anchorName ApplicativeOption}`Applicative`.
{anchorName ApplicativeOption}`seq` is much like {anchorName FunctorNames}`map`: it allows a function to be used in order to transform the contents of a datatype.
However, with {anchorName ApplicativeOption}`seq`, the function is itself contained in the datatype: {anchorTerm seqType}`f (α → β) → (Unit → f α) → f β`.
Having the function under the type {anchorName seqType}`f` allows the {anchorName ApplicativeOption}`Applicative` instance to control how the function is applied, while {anchorName FunctorNames}`Functor.map` unconditionally applies a function.
The second argument has a type that begins with {anchorTerm seqType}`Unit →` to allow the definition of {anchorName ApplicativeOption}`seq` to short-circuit in cases where the function will never be applied.

この短絡的なふるまいの真価は、{anchorTerm ApplicativeOption}`Applicative Option` のインスタンスで見ることができます：

```anchor ApplicativeOption
instance : Applicative Option where
  pure x := .some x
  seq f x :=
    match f with
    | none => none
    | some g => g <$> x ()
```
このケースにおいて、{anchorName ApplicativeOption}`seq` に適用する関数が無ければ、引数を計算する必要もないので {anchorName ApplicativeOption}`x` が呼ばれることはありません。同じことが {anchorName ApplicativeExcept}`Except` の {anchorName ApplicativeExcept}`Applicative` インスタンスにも当てはまります：

```anchor ApplicativeExcept
instance : Applicative (Except ε) where
  pure x := .ok x
  seq f x :=
    match f with
    | .error e => .error e
    | .ok g => g <$> x ()
```
この短絡的な挙動は関数自体というよりも、関数を_取り囲む_ {anchorName AlternativeOption}`Option` や {anchorName ApplicativeExcept}`Except` の構造にのみ依存します。

Monads can be seen as a way of capturing the notion of sequentially executing statements into a pure functional language.
The result of one statement can affect which further statements run.
This can be seen in the type of {anchorName bindType}`bind`: {anchorTerm bindType}`m α → (α → m β) → m β`.
The first statement's resulting value is an input into a function that computes the next statement to execute.
Successive uses of {anchorName bindType}`bind` are like a sequence of statements in an imperative programming language, and {anchorName bindType}`bind` is powerful enough to implement control structures like conditionals and loops.

このアナロジーに従うと、{anchorName ApplicativeId}`Applicative` は副作用を持つ言語での関数適用を捉えたものと言えます。KotlinやC#のような言語では、関数の引数は左から右に評価されます。先に評価された引数によって実行される副作用は、その後の引数によって実行される副作用よりも先に発生します。しかし、関数は引数の特定の_値_に依存するカスタムの短絡演算子を実装するほど強力ではありません。

Typically, {anchorName ApplicativeExtendsFunctorOne}`seq` is not invoked directly.
Instead, the operator {lit}`<*>` is used.
This operator wraps its second argument in {lit}`fun () => ...`, simplifying the call site.
In other words, {anchorTerm seqSugar}`E1 <*> E2` is syntactic sugar for {anchorTerm seqSugar}`Seq.seq E1 (fun () => E2)`.


The key feature that allows {anchorName ApplicativeExtendsFunctorOne}`seq` to be used with multiple arguments is that a multiple-argument Lean function is really a single-argument function that returns another function that's waiting for the rest of the arguments.
In other words, if the first argument to {anchorName ApplicativeExtendsFunctorOne}`seq` is awaiting multiple arguments, then the result of the {anchorName ApplicativeExtendsFunctorOne}`seq` will be awaiting the rest.
For example, {anchorTerm somePlus}`some Plus.plus` can have the type {anchorTerm somePlus}`Option (Nat → Nat → Nat)`.
Providing one argument, {anchorTerm somePlusFour}`some Plus.plus <*> some 4`, results in the type {anchorTerm somePlusFour}`Option (Nat → Nat)`.
This can itself be used with {anchorName ApplicativeExtendsFunctorOne}`seq`, so {anchorTerm somePlusFourSeven}`some Plus.plus <*> some 4 <*> some 7` has the type {anchorTerm somePlusFourSeven}`Option Nat`.

すべての関手がアプリカティブにはなりません。{anchorName Pair}`Pair` は組み込みの直積型 {anchorName names}`Prod` のようなものです：

```anchor Pair
structure Pair (α β : Type) : Type where
  first : α
  second : β
```
Like {anchorName ApplicativeExcept}`Except`, {anchorTerm PairType}`Pair` has type {anchorTerm PairType}`Type → Type → Type`.
This means that {anchorTerm FunctorPair}`Pair α` has type {anchorTerm PairType}`Type → Type`, and a {anchorName FunctorPair}`Functor` instance is possible:

```anchor FunctorPair
instance : Functor (Pair α) where
  map f x := ⟨x.first, f x.second⟩
```
これは {anchorName FunctorPair}`Functor` の約定に従います。

The two properties to check are that {anchorEvalStep checkPairMapId 0}`id <$> Pair.mk x y`{lit}` = `{anchorEvalStep checkPairMapId 2}`Pair.mk x y` and that {anchorEvalStep checkPairMapComp1 0}`f <$> g <$> Pair.mk x y`{lit}` = `{anchorEvalStep checkPairMapComp2 0}`(f ∘ g) <$> Pair.mk x y`.
The first property can be checked by just stepping through the evaluation of the left side, and noticing that it evaluates to the right side:
```anchorEvalSteps checkPairMapId
id <$> Pair.mk x y
===>
Pair.mk x (id y)
===>
Pair.mk x y
```
2つ目は、両辺を逐一評価し、同じ結果が得られることを確認します：
```anchorEvalSteps checkPairMapComp1
f <$> g <$> Pair.mk x y
===>
f <$> Pair.mk x (g y)
===>
Pair.mk x (f (g y))
```
```anchorEvalSteps checkPairMapComp2
(f ∘ g) <$> Pair.mk x y
===>
Pair.mk x ((f ∘ g) y)
===>
Pair.mk x (f (g y))
```

Attempting to define an {anchorName ApplicativeExcept}`Applicative` instance, however, does not work so well.
It will require a definition of {anchorName Pairpure (show := pure)}`Pair.pure`:
```anchor Pairpure
def Pair.pure (x : β) : Pair α β := _
```
```anchorError Pairpure
don't know how to synthesize placeholder
context:
β α : Type
x : β
⊢ Pair α β
```
スコープ内に {anchorName Pairpure2}`β` 型の値（つまり {anchorName Pairpure2}`x` ）があり、アンダースコアからのエラーメッセージは、次のステップとしてコンストラクタ {anchorName Pairpure2}`Pair.mk` を使用することを示唆しています：
```anchor Pairpure2
def Pair.pure (x : β) : Pair α β := Pair.mk _ x
```
```anchorError Pairpure2
don't know how to synthesize placeholder for argument `first`
context:
β α : Type
x : β
⊢ α
```
Unfortunately, there is no {anchorName Pairpure2}`α` available.
Because {anchorName Pairpure2 (show := pure)}`Pair.pure` would need to work for _all possible types_ {anchorName Pairpure2}`α` to define an instance of {anchorTerm ApplicativePair}`Applicative (Pair α)`, this is impossible.
After all, a caller could choose {anchorName Pairpure2}`α` to be {anchorName ApplicativePair}`Empty`, which has no values at all.

# 非モナドなアプリカティブ関手
%%%
tag := "validate"
%%%

フォームへのユーザ入力のバリデーションにあたっては、いちいち1つずつエラーを報告するのではなく、まとめて一度にエラーを出すことが一般的に最善と考えられています。これによってユーザはフィールドごとにエラーをうんざりしながら修正することなく、コンピュータに受け入れられるために何が必要かを概観することができます。

理想的には、ユーザ入力のバリデーションは、それを行う関数の型に現れます。この関数はチェックが行われたことを体現するデータ型を返却すべきです。例えば、テキストボックスに数値が含まれているかどうかをチェックする関数は、実際の数値型を返すべきです。バリデーションのルーチンは、入力がバリデーションを通過しなかったことを例外を投げることで表現できます。しかし、例外には大きな欠点があります：最初のエラーでプログラムが終了してしまうため、エラーのリストを蓄積することができないのです。

一方で、エラーのリストを蓄積し、リストが空でなければ失敗にする一般的な設計パターンにも問題があります。入力データの各部分をバリデーションする {kw}`if` 文の長くネストされた列はメンテナンス性に欠け、出てきたエラーメッセージから何個かのエラーをいともたやすく見落とすでしょう。理想的には、バリデーションは新しい値を返しつつエラーメッセージを自動的に追跡して蓄積するようなAPIを使って動作するものであってほしいでしょう。

{anchorName Validate}`Validate` というアプリカティブ関手はまさにそんなAPIを実装する1つの方法を提供します。{anchorName ApplicativeExcept}`Except` モナドのように、{anchorName Validate}`Validate` によってバリデーションされたデータを正確に特徴づける新しい値を構築することができます。しかし一方で {anchorName ApplicativeExcept}`Except` と異なり、リストが空かどうかをチェックし忘れるリスク無しに複数のエラーを蓄積することができます。

## ユーザ入力
%%%
tag := "user-input"
%%%
ユーザ入力の例として、次のような構造を考えてみましょう：

```anchor RawInput
structure RawInput where
  name : String
  birthYear : String
```
実装ビジネスロジックは以下の通りです：
 1. The name may not be empty
 2. The birth year must be numeric and non-negative
 3. The birth year must be greater than 1900, and less than or equal to the year in which the form is validated

これらをデータ型として表現するには、_部分型_と呼ばれる新しい機能が必要になります。このツールがあれば、バリデーションのフレームワークをエラーを追跡するアプリカティブ関手を使って書くことができ、バリデーションルールもこのフレームワークで実装することができます。

## 部分型
%%%
tag := "subtypes"
%%%

これらの条件を表現するにあたって最も簡単なのは、{anchorName Subtype}`Subtype` と呼ばれるLeanの型を1つ追加することです：

```anchor Subtype
structure Subtype {α : Type} (p : α → Prop) where
  val : α
  property : p val
```
This structure has two type parameters: an implicit parameter that is the type of data {anchorName Subtype}`α`, and an explicit parameter {anchorName Subtype}`p` that is a predicate over {anchorName Subtype}`α`.
A _predicate_ is a logical statement with a variable in it that can be replaced with a value to yield an actual statement, like the {ref "overloading-indexing"}[parameter to {moduleName}`GetElem`] that describes what it means for an index to be in bounds for a lookup.
In the case of {anchorName Subtype}`Subtype`, the predicate slices out some subset of the values of {anchorName Subtype}`α` for which the predicate holds.
The structure's two fields are, respectively, a value from {anchorName Subtype}`α` and evidence that the value satisfies the predicate {anchorName Subtype}`p`.
Lean has special syntax for {anchorName Subtype}`Subtype`.
If {anchorName Subtype}`p` has type {anchorTerm Subtype}`α → Prop`, then the type {anchorTerm subtypeSugarIn}`Subtype p` can also be written {anchorTerm subtypeSugar}`{x : α // p x}`, or even {anchorTerm subtypeSugar2}`{x // p x}` when the type {anchorName Subtype}`α` can be inferred automatically.

{ref "positive-numbers"}[正の整数を帰納的な型として表現すること] は明快で、プログラムしやすいです。しかし、これには重要な欠点があります。{anchorName names}`Nat` と {anchorName names}`Int` はLeanプログラムにおいては普通の帰納型の構造を持っていますが、コンパイラはこれらを特別に扱い、高速な任意精度の数値ライブラリを使用して実装します。これは後から追加されるユーサ定義型には当てはまりません。しかし、{anchorName names}`Nat` の部分型を0以外の数に制限することで、コンパイル時に0を除きながら効率的な表現を使用することができます：

```anchor FastPos
def FastPos : Type := {x : Nat // x > 0}
```

最も小さい正の整数はもちろん1です。さて、これは帰納型のコンストラクタではなく、角括弧で構成される構造体のインスタンスです。第1引数は基礎となる {anchorName FastPos}`Nat` で、第2引数はその {anchorName FastPos}`Nat` が0より大きいという根拠です：

```anchor one
def one : FastPos := ⟨1, by decide⟩
```
The proposition {anchorTerm onep}`1 > 0` is decidable, so the {tactic}`decide` tactic produces the necessary evidence.
The {anchorName OfNatFastPos}`OfNat` instance is very much like that for {anchorName Pos (module:=Examples.Classes)}`Pos`, except it uses a short tactic proof to provide evidence that {lit}`n + 1 > 0`:

```anchor OfNatFastPos
instance : OfNat FastPos (n + 1) where
  ofNat := ⟨n + 1, by simp⟩
```
Here, {tactic}`simp` is needed because {tactic}`decide` requires concrete values, but the proposition in question is {anchorTerm OfNatFastPosp}`n + 1 > 0`.

部分型は諸刃の剣です。これによってバリデーションルールの効率的な表現を可能にしますが、これらのルールを維持する負担をライブラリのユーザに移し、ユーザは重要な不変量に違反していないことを_証明_しなければなりません。一般的には、ライブラリの内部で使用し、すべての不変量が満たされていることを自動的に保障するAPIをユーザに提供し、必要な証明はライブラリの内部で行うのが良いでしょう。

ある {anchorName NatFastPosRemarks}`α` 型の値が {anchorTerm NatFastPosRemarks}`{x : α // p x}` の部分型に含まれるかどうかを調べるには、通常 {anchorTerm NatFastPosRemarks}`p x` という命題が決定可能である必要があります。{ref "equality-and-ordering"}[等式と順序クラスについての節] では、決定可能な命題を {kw}`if` と一緒に使用する方法について説明しました。{kw}`if` を決定可能な命題で使用する場合、名前を指定することができます。{kw}`then` ブランチでは、その名前は命題が真であることの根拠に束縛され、{kw}`else` ブランチでは命題が偽であることの根拠に束縛されます。これは、与えられた {anchorName NatFastPos}`Nat` が正であるかどうかをチェックする時に便利です：

```anchor NatFastPos
def Nat.asFastPos? (n : Nat) : Option FastPos :=
  if h : n > 0 then
    some ⟨n, h⟩
  else none
```
{kw}`then` ブランチでは、{anchorName NatFastPos}`h` は {anchorTerm NatFastPos}`n > 0` という根拠に束縛され、この根拠は {anchorName Subtype}`Subtype` のコンストラクタの第2引数として使うことができます。


## 入力のバリデーション
%%%
tag := "validated-input"
%%%

バリデーションされたユーザ入力は、以下の技術を駆使してビジネスロジックを表現した構造体です：
 * The structure type itself encodes the year in which it was checked for validity, so that {anchorTerm CheckedInputEx}`CheckedInput 2019` is not the same type as {anchorTerm CheckedInputEx}`CheckedInput 2020`
 * The birth year is represented as a {anchorName CheckedInput}`Nat` rather than a {anchorName CheckedInput}`String`
 * Subtypes are used to constrain the allowed values in the name and birth year fields

```anchor CheckedInput
structure CheckedInput (thisYear : Nat) : Type where
  name : {n : String // n ≠ ""}
  birthYear : {y : Nat // y > 1900 ∧ y ≤ thisYear}
```

:::paragraph
入力のバリデータは現在の年と {anchorName RawInput}`RawInput` を引数に取り、チェック済みの入力か、少なくとも1つのバリデーション失敗のどちらかを返すべきです。これは {anchorName Validate}`Validate` 型で表されます：
```anchor Validate
inductive Validate (ε α : Type) : Type where
  | ok : α → Validate ε α
  | errors : NonEmptyList ε → Validate ε α
```
見た目は {anchorName ApplicativeExcept}`Except` によく似ています。唯一の違いは、{anchorName Validate}`errors` コンストラクタに複数の失敗を含めることができる点です。
:::

{anchorName Validate}`Validate` is a functor.
Mapping a function over it transforms any successful value that might be present, just as in the {anchorName FunctorValidate}`Functor` instance for {anchorName ApplicativeExcept}`Except`:

```anchor FunctorValidate
instance : Functor (Validate ε) where
  map f
   | .ok x => .ok (f x)
   | .errors errs => .errors errs
```

{anchorName ApplicativeValidate}`Validate` の {anchorName ApplicativeValidate}`Applicative` インスタンスには {anchorName ApplicativeExcept}`Except` のインスタンスと重要な違いがあります：{anchorName ApplicativeExcept}`Except` のインスタンスは最初に遭遇したエラーで終了するのに対して、{anchorName ApplicativeValidate}`Validate` のインスタンスは関数と引数のブランチの_両方_からのすべてのエラーを蓄積することに注意を払っています：

```anchor ApplicativeValidate
instance : Applicative (Validate ε) where
  pure := .ok
  seq f x :=
    match f with
    | .ok g => g <$> (x ())
    | .errors errs =>
      match x () with
      | .ok _ => .errors errs
      | .errors errs' => .errors (errs ++ errs')
```

:::paragraph
{anchorName ApplicativeValidate}`.errors` を {anchorName Validate}`NonEmptyList` のコンストラクタと一緒に使うと少し冗長になります。{anchorName reportError}`reportError` のような補助関数によって可読性が上がります。このアプリケーションでは、エラーのレポートはフィールド名とメッセージの組み合わせで構成されます：

```anchor Field
def Field := String
```

```anchor reportError
def reportError (f : Field) (msg : String) : Validate (Field × String) α :=
  .errors { head := (f, msg), tail := [] }
```
:::

{anchorName ApplicativeValidate}`Validate` の {anchorName ApplicativeValidate}`Applicative` インスタンスでは、各フィールドのチェック手順を個別に記述し、組み合わせることができます。名前のチェックでは、文字列が空でないことを確認し、その根拠を {anchorName Subtype}`Subtype` という形で返します。これは {kw}`if` の根拠による束縛のバージョンを使用しています：

```anchor checkName
def checkName (name : String) :
    Validate (Field × String) {n : String // n ≠ ""} :=
  if h : name = "" then
    reportError "name" "Required"
  else pure ⟨name, h⟩
```
{kw}`then` ブランチでは、{anchorName checkName}`h` は {anchorTerm checkName}`name = ""` という根拠に束縛され、{kw}`else` ブランチでは {lit}`¬name = ""` という根拠に束縛されます。

It's certainly the case that some validation errors make other checks impossible.
For example, it makes no sense to check whether the birth year field is greater than 1900 if a confused user wrote the word {anchorTerm checkDavidSyzygy}`"syzygy"` instead of a number.
Checking the allowed range of the number is only meaningful after ensuring that the field in fact contains a number.
This can be expressed using the function {anchorName ValidateAndThen (show := andThen)}`Validate.andThen`:

```anchor ValidateAndThen
def Validate.andThen (val : Validate ε α)
    (next : α → Validate ε β) : Validate ε β :=
  match val with
  | .errors errs => .errors errs
  | .ok x => next x
```
この関数の型シグネチャは {anchorTerm bindType}`Monad` インスタンスの {anchorName bindType}`bind` として使用するのに適していますが、そうしないのにはれっきとした理由があります。それについては {ref "additional-stipulations"}[{anchorName ApplicativeExcept}`Applicative` の約定を説明する節] で説明します。

To check that the birth year is a number, a built-in function called {anchorTerm CheckedInputEx}`String.Slice.toNat? : String.Slice → Option Nat` is useful.
It's most user-friendly to eliminate leading and trailing whitespace first using {anchorName CheckedInputEx}`String.trimAscii`:

```anchor checkYearIsNat
def checkYearIsNat (year : String) : Validate (Field × String) Nat :=
  match year.trimAscii.toNat? with
  | none => reportError "birth year" "Must be digits"
  | some n => pure n
```

:::paragraph
提供された年が予想される範囲内であることをチェックするには、{kw}`if` の根拠提供の形式をネストして使用します：

```anchor checkBirthYear
def checkBirthYear (thisYear year : Nat) :
    Validate (Field × String) {y : Nat // y > 1900 ∧ y ≤ thisYear} :=
  if h : year > 1900 then
    if h' : year ≤ thisYear then
      pure ⟨year, by simp [*]⟩
    else reportError "birth year" s!"Must be no later than {thisYear}"
  else reportError "birth year" "Must be after 1900"
```
:::

:::paragraph
最後に、これら3つの要素を {anchorTerm checkInput}`<*>` を使って結合します：

```anchor checkInput
def checkInput (year : Nat) (input : RawInput) :
    Validate (Field × String) (CheckedInput year) :=
  pure CheckedInput.mk <*>
    checkName input.name <*>
    (checkYearIsNat input.birthYear).andThen fun birthYearAsNat =>
      checkBirthYear year birthYearAsNat
```
:::

:::paragraph
{anchorName checkDavid1984}`checkInput` をテストしてみると、実際に複数のフィードバックを返してくれることがわかるでしょう：
```anchor checkDavid1984
#eval checkInput 2023 {name := "David", birthYear := "1984"}
```
```anchorInfo checkDavid1984
Validate.ok { name := "David", birthYear := 1984 }
```
```anchor checkBlank2045
#eval checkInput 2023 {name := "", birthYear := "2045"}
```
```anchorInfo checkBlank2045
Validate.errors { head := ("name", "Required"), tail := [("birth year", "Must be no later than 2023")] }
```
```anchor checkDavidSyzygy
#eval checkInput 2023 {name := "David", birthYear := "syzygy"}
```
```anchorInfo checkDavidSyzygy
Validate.errors { head := ("birth year", "Must be digits"), tail := [] }
```
:::

{anchorName checkInput}`checkInput` による入力のバリデーションは、{anchorName MonadExtends}`Monad` に対する {anchorName ApplicativeNames}`Applicative` の重要な利点を示しています。なぜなら、{lit}`>>=` は最初のステップの値に基づいて残りのプログラムを変更するのに十分なパワーを提供するため、最初のステップから渡される値を_受け取らなくてはならないからです_。もし値を受け取らなかった場合（例えばエラーが発生した場合）、{lit}`>>=` はプログラムの残りの部分を実行することができません。{anchorName Validate}`Validate` はどんな時でもプログラムの残りの部分を実行することが有用である理由を示しています：それ以前のデータが不要なケースでは、プログラムの残りの部分を実行することで有用な情報（この場合はより多くのバリデーションエラー）を得ることができます。{anchorName ApplicativeNames}`Applicative` の {lit}`<*>` は結果を再結合する前に両方の引数を実行することができます。同様に、{lit}`>>=` は逐次実行を強制します。各ステップは、次のステップを実行する前に完了しなければなりません。一般的にはこれは便利ですが、プログラムの実際のデータ依存関係から自然に生まれる異なるスレッドの並列実行を不可能にしてしまいます。{anchorName MonadExtends}`Monad` のようなより強力な抽象化によって、API利用者が利用できる柔軟性は向上しますが、API実装者が利用できる柔軟性は低下します。
