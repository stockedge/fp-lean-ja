module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.FunctorApplicativeMonad"

#doc (Manual) "オルタナティブ" =>
%%%
tag := "alternative"
file := "Alternatives"
%%%


# 失敗からの復帰
%%%
tag := "alternative-recovery"
%%%

{anchorName Validate}`Validate` は入力を受け付ける方法が複数ある場合にも使用することができます。{anchorName RawInput}`RawInput` の形式の入力に対して前節の方法の代わりに、レガシーなシステムからの慣習に則ったビジネスルールは以下のようになります：

 1. All human users must provide a birth year that is four digits.
 2. Users born prior to 1970 do not need to provide names, due to incomplete older records.
 3. Users born after 1970 must provide names.
 4. Companies should enter {anchorTerm checkCompany}`"FIRM"` as their year of birth and provide a company name.

1970年生まれの利用者に該当する規定はありません。これに該当する場合は入力を諦めるか、誕生年を偽るか、このサービスの会社に電話をかけるかのいずれかになるでしょう。この会社は、これはビジネス上許容できるコストだと考えています。

以下の帰納型は、これらの記述されたルールに基づいた値を表現しています：

```anchor LegacyCheckedInput
abbrev NonEmptyString := {s : String // s ≠ ""}

inductive LegacyCheckedInput where
  | humanBefore1970 :
    (birthYear : {y : Nat // y > 999 ∧ y < 1970}) →
    String →
    LegacyCheckedInput
  | humanAfter1970 :
    (birthYear : {y : Nat // y > 1970}) →
    NonEmptyString →
    LegacyCheckedInput
  | company :
    NonEmptyString →
    LegacyCheckedInput
deriving Repr
```

しかし、このルールに対応するバリデータは3つのケースすべてに対応しなければならないため、前節のものより複雑になります。入れ子になった一連の {kw}`if` 式として書くこともできますが、3つのケースを個別に設計しそれらを組み合わせる方が簡単です。そのためには、エラーメッセージを保持しながら失敗から回復する手段が必要になります：

```anchor ValidateorElse
def Validate.orElse
    (a : Validate ε α)
    (b : Unit → Validate ε α) :
    Validate ε α :=
  match a with
  | .ok x => .ok x
  | .errors errs1 =>
    match b () with
    | .ok x => .ok x
    | .errors errs2 => .errors (errs1 ++ errs2)
```

This pattern of recovery from failures is common enough that Lean has built-in syntax for it, attached to a type class named {anchorName OrElse}`OrElse`:

```anchor OrElse
class OrElse (α : Type) where
  orElse : α → (Unit → α) → α
```
The expression {anchorTerm OrElseSugar}`E1 <|> E2` is short for {anchorTerm OrElseSugar}`OrElse.orElse E1 (fun () => E2)`.
An instance of {anchorName OrElse}`OrElse` for {anchorName Validate}`Validate` allows this syntax to be used for error recovery:

```anchor OrElseValidate
instance : OrElse (Validate ε α) where
  orElse := Validate.orElse
```

{anchorName LegacyCheckedInput}`LegacyCheckedInput` のバリデータは各コンストラクタのバリデータから構築することができます。会社用のルールでは誕生年は文字列 {anchorTerm checkCompany}`"FIRM"` でなければならず、名前は空であってはなりません。しかし、コンストラクタ {anchorName names1}`LegacyCheckedInput.company` は誕生年をまったく表現しないため、単に {anchorTerm checkCompanyProv}`<*>` を使ってバリデーションすることはできません。ポイントは引数を無視する {anchorTerm checkCompanyProv}`<*>` 関数を使うことです。

型にこの根拠を付与することなく、論理条件が成立することをチェックするには {anchorName checkThat}`checkThat` を使用します：

```anchor checkThat
def checkThat (condition : Bool)
    (field : Field) (msg : String) :
    Validate (Field × String) Unit :=
  if condition then pure () else reportError field msg
```
この {anchorName checkCompanyProv}`checkCompany` の定義は {anchorName checkCompanyProv}`checkThat` を使用し、その結果の {anchorName checkThat}`Unit` 値を捨てています：

```anchor checkCompanyProv
def checkCompany (input : RawInput) :
    Validate (Field × String) LegacyCheckedInput :=
  pure (fun () name => .company name) <*>
    checkThat (input.birthYear == "FIRM")
      "birth year" "FIRM if a company" <*>
    checkName input.name
```

However, this definition is quite noisy.
It can be simplified in two ways.
The first is to replace the first use of {anchorTerm checkCompanyProv}`<*>` with a specialized version that automatically ignores the value returned by the first argument, called {anchorTerm checkCompany}`*>`.
This operator is also controlled by a type class, called {anchorName ClassSeqRight}`SeqRight`, and {anchorTerm seqRightSugar}`E1 *> E2` is syntactic sugar for {anchorTerm seqRightSugar}`SeqRight.seqRight E1 (fun () => E2)`:

```anchor ClassSeqRight
class SeqRight (f : Type → Type) where
  seqRight : f α → (Unit → f β) → f β
```
{anchorName ClassSeqRight}`seqRight` の実装には {anchorName fakeSeq}`seq` によるデフォルト実装：{lit}`seqRight (a : f α) (b : Unit → f β) : f β := pure (fun _ x => x) <*> a <*> b ()` が存在します。

{anchorName ClassSeqRight}`seqRight` を使うことで、{anchorName checkCompanyProv2}`checkCompany` はもっとシンプルになります：

```anchor checkCompanyProv2
def checkCompany (input : RawInput) :
    Validate (Field × String) LegacyCheckedInput :=
  checkThat (input.birthYear == "FIRM")
    "birth year" "FIRM if a company" *>
  pure .company <*> checkName input.name
```
One more simplification is possible.
For every {anchorName ApplicativeExcept}`Applicative`, {anchorTerm ApplicativeLaws}`pure f <*> E` is equivalent to {anchorTerm ApplicativeLaws}`f <$> E`.
In other words, using {anchorName fakeSeq}`seq` to apply a function that was placed into the {anchorName ApplicativeExtendsFunctorOne}`Applicative` type using {anchorName ApplicativeExtendsFunctorOne}`pure` is overkill, and the function could have just been applied using {anchorName ApplicativeLaws}`Functor.map`.
This simplification yields:

```anchor checkCompany
def checkCompany (input : RawInput) :
    Validate (Field × String) LegacyCheckedInput :=
  checkThat (input.birthYear == "FIRM")
    "birth year" "FIRM if a company" *>
  .company <$> checkName input.name
```

{anchorName LegacyCheckedInput}`LegacyCheckedInput` の残り2つのコンストラクタは、フィールドに部分型を使用しています。部分型をチェックする汎用的なツールがあれば、さらに読みやすくなるでしょう：

```anchor checkSubtype
def checkSubtype {α : Type} (v : α) (p : α → Prop) [Decidable (p v)]
    (err : ε) : Validate ε {x : α // p x} :=
  if h : p v then
    pure ⟨v, h⟩
  else
    .errors { head := err, tail := [] }
```
関数の引数リストにて、引数 {anchorName checkSubtype}`v` と {anchorName checkSubtype}`p` を指定した後に {anchorTerm checkSubtype}`[Decidable (p v)]` という型クラスが来ていることがミソです。そうでなければ手動で指定した値ではなく、自動的な暗黙の引数を追加で参照することになります。{anchorName checkSubtype}`Decidable` インスタンスは、命題 {anchorTerm checkSubtype}`p v` を {kw}`if` を使ってチェックできるようにするものです。

人間についての2つのケースでは追加の道具は必要ありません：

```anchor checkHumanBefore1970
def checkHumanBefore1970 (input : RawInput) :
    Validate (Field × String) LegacyCheckedInput :=
  (checkYearIsNat input.birthYear).andThen fun y =>
    .humanBefore1970 <$>
      checkSubtype y (fun x => x > 999 ∧ x < 1970)
        ("birth year", "less than 1970") <*>
      pure input.name
```

```anchor checkHumanAfter1970
def checkHumanAfter1970 (input : RawInput) :
    Validate (Field × String) LegacyCheckedInput :=
  (checkYearIsNat input.birthYear).andThen fun y =>
    .humanAfter1970 <$>
      checkSubtype y (· > 1970)
        ("birth year", "greater than 1970") <*>
      checkName input.name
```

以上の3つのケースのバリデータは {anchorTerm OrElseSugar}`<|>` を使って組み合わせることができます：

```anchor checkLegacyInput
def checkLegacyInput (input : RawInput) :
    Validate (Field × String) LegacyCheckedInput :=
  checkCompany input <|>
  checkHumanBefore1970 input <|>
  checkHumanAfter1970 input
```

成功したケースでは、期待通りに {anchorName LegacyCheckedInput}`LegacyCheckedInput` のコンストラクタが返されます：
```anchor trollGroomers
#eval checkLegacyInput ⟨"Johnny's Troll Groomers", "FIRM"⟩
```
```anchorInfo trollGroomers
Validate.ok (LegacyCheckedInput.company "Johnny's Troll Groomers")
```
```anchor johnny
#eval checkLegacyInput ⟨"Johnny", "1963"⟩
```
```anchorInfo johnny
Validate.ok (LegacyCheckedInput.humanBefore1970 1963 "Johnny")
```
```anchor johnnyAnon
#eval checkLegacyInput ⟨"", "1963"⟩
```
```anchorInfo johnnyAnon
Validate.ok (LegacyCheckedInput.humanBefore1970 1963 "")
```

最悪の入力においては、起こりうるすべての失敗が返されます：
```anchor allFailures
#eval checkLegacyInput ⟨"", "1970"⟩
```
```anchorInfo allFailures
Validate.errors
  { head := ("birth year", "FIRM if a company"),
    tail := [("name", "Required"),
             ("birth year", "less than 1970"),
             ("birth year", "greater than 1970"),
             ("name", "Required")] }
```


# {lit}`Alternative` クラス
%%%
tag := "Alternative"
%%%

多くの型が失敗と復帰の概念をサポートしています。{ref "nondeterministic-search"}[様々なモナドでの算術式の評価] についての節で定義した {anchorName AlternativeMany}`Many` モナドや、{anchorName AlternativeOption}`Option` 型はそのような型の1つです。どちらも失敗に対して理由を付与しません（一方で {anchorName ApplicativeExcept}`Except` と {anchorName Validate}`Validate` では何が間違っていたのかを示す必要があります）。

{anchorName FakeAlternative}`Alternative` クラスはアプリカティブ関手に失敗と復帰のための演算子を追加したものとして記述されます：

```anchor FakeAlternative
class Alternative (f : Type → Type) extends Applicative f where
  failure : f α
  orElse : f α → (Unit → f α) → f α
```
{anchorTerm misc}`Add α` の実装者が {anchorTerm misc}`HAdd α α α` のインスタンスをタダで取得できるように、{anchorName FakeAlternative}`Alternative` の実装者は {anchorName OrElse}`OrElse` インスタンスを何もせずに手に入れることができます：

```anchor AltOrElse
instance [Alternative f] : OrElse (f α) where
  orElse := Alternative.orElse
```

{anchorName ApplicativeOption}`Option` に対する {anchorName FakeAlternative}`Alternative` は引数のうち一番初めの非 {anchorName ApplicativeOption}`none` を保持するように実装されます：

```anchor AlternativeOption
instance : Alternative Option where
  failure := none
  orElse
    | some x, _ => some x
    | none, y => y ()
```
同様に、{anchorName AlternativeMany}`Many` の実装は {moduleName (module := Examples.Monads.Many)}`Many.union` の一般的な構造に従っていますが、遅延評価のための {anchorName guard}`Unit` パラメータの配置が異なるため若干の違いがあります：

```anchor AlternativeMany
def Many.orElse : Many α → (Unit → Many α) → Many α
  | .none, ys => ys ()
  | .more x xs, ys => .more x (fun () => orElse (xs ()) ys)

instance : Alternative Many where
  failure := .none
  orElse := Many.orElse
```

他の型クラスと同様に、{anchorName FakeAlternative}`Alternative` は {anchorName FakeAlternative}`Alternative` を実装したアプリカティブ関手_すべて_に対して機能する様々な操作を定義することができます。最も重要なもののの1つは {anchorName guard}`guard` で、これは決定可能な命題が偽の場合に {anchorName guard}`failure` を実行します：

```anchor guard
def guard [Alternative f] (p : Prop) [Decidable p] : f Unit :=
  if p then
    pure ()
  else failure
```
これはモナドを使ったプログラムの実行を早期に終了させるのに非常に便利です。{anchorName evenDivisors}`Many` においては、ある自然数に対するすべての偶数の約数を計算する以下のプログラムのように、検索の分岐全体をフィルタリングするために使うことができます：

```anchor evenDivisors
def Many.countdown : Nat → Many Nat
  | 0 => .none
  | n + 1 => .more n (fun () => countdown n)

def evenDivisors (n : Nat) : Many Nat := do
  let k ← Many.countdown (n + 1)
  guard (k % 2 = 0)
  guard (n % k = 0)
  pure k
```
{anchorTerm evenDivisors20}`20` に対して実行すると予想通りの結果を得ます：
```anchor evenDivisors20
#eval (evenDivisors 20).takeAll
```
```anchorInfo evenDivisors20
[20, 10, 4, 2]
```


# 演習問題
%%%
tag := "Alternative-exercises"
%%%

## バリデータの利便性向上
%%%
tag := none
%%%

{anchorTerm OrElseSugar}`<|>` を使用した {anchorName Validate}`Validate` プログラムから返されるエラーは読みにくいものになります。というのも、あるエラーがエラーのリストに含まれているということは、ただ単にそのエラーがバリデーション中の経路の_どこか_で発生したということを意味します。より構造化されたエラーレポートがあれば、ユーザをより正確に導くことができます：

 * Replace the {anchorName Validate}`NonEmptyList` in {anchorName misc}`Validate.errors` with a bare type variable, and then update the definitions of the {anchorTerm ApplicativeValidate}`Applicative (Validate ε)` and {anchorTerm OrElseValidate}`OrElse (Validate ε α)` instances to require only that there be an {anchorTerm misc}`Append ε` instance available.
 * Define a function {anchorTerm misc}`Validate.mapErrors : Validate ε α → (ε → ε') → Validate ε' α` that transforms all the errors in a validation run.
 * Using the datatype {anchorName TreeError}`TreeError` to represent errors, rewrite the legacy validation system to track its path through the three alternatives.
 * Write a function {anchorTerm misc}`report : TreeError → String` that outputs a user-friendly view of the {anchorName TreeError}`TreeError`'s accumulated warnings and errors.

```anchor TreeError
inductive TreeError where
  | field : Field → String → TreeError
  | path : String → TreeError → TreeError
  | both : TreeError → TreeError → TreeError

instance : Append TreeError where
  append := .both
```
