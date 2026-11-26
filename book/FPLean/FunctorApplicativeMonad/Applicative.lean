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

アプリカティブ関手（applicative functor）とは関手に {anchorName ApplicativeOption}`pure` と {anchorName ApplicativeOption}`seq` の2つの追加の操作を持ったもののことです。{anchorName ApplicativeOption}`pure` は {anchorName ApplicativeLaws}`Monad` でも同じ演算子が用いられています。それもそのはずで、実は {anchorName ApplicativeLaws}`Monad` は {anchorName ApplicativeOption}`Applicative` を継承しているからです。{anchorName ApplicativeOption}`seq` は {anchorName FunctorNames}`map` とよく似た演算子です：これによって、ある関数をデータ型の中身を変換するために使用することができます。しかし、{anchorName ApplicativeOption}`seq` では、関数自体がデータ型に含まれています：{anchorTerm seqType}`f (α → β) → (Unit → f α) → f β`。{anchorName FunctorNames}`Functor.map` が無条件に関数適用するのに対して、関数を {anchorName seqType}`f` 型の下に持つことで、{anchorName ApplicativeOption}`Applicative` インスタンスは関数の適用方法を制御することができます。2番目の引数には {anchorTerm seqType}`Unit →` で始まる型を指定することで、関数が適用されない場合に {anchorName ApplicativeOption}`seq` の定義をショートカットできるようにしています。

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

モナドは文を順次実行するという概念を純粋関数型言語に取り込むための方法とみなすことができます。ある文の結果はそれ以降の文の実行に影響を及ぼすことができます。これは {anchorName bindType}`bind` の型：{anchorTerm bindType}`m α → (α → m β) → m β` に見ることができます。最初の文の結果の値は、次に実行する文を計算する関数への入力となります。{anchorName bindType}`bind` の連続した使用は命令型プログラミング言語における文の列のようなものです。{anchorName bindType}`bind` は強力であり、条件分岐やループのような制御構造を実装することも十分可能です。

このアナロジーに従うと、{anchorName ApplicativeId}`Applicative` は副作用を持つ言語での関数適用を捉えたものと言えます。KotlinやC#のような言語では、関数の引数は左から右に評価されます。先に評価された引数によって実行される副作用は、その後の引数によって実行される副作用よりも先に発生します。しかし、関数は引数の特定の_値_に依存するカスタムの短絡演算子を実装するほど強力ではありません。

通常、{anchorName ApplicativeExtendsFunctorOne}`seq` は直接呼び出されません。その代わりに {lit}`<*>` という演算子が使われます。この演算子は第二引数を {lit}`fun () => ...` で包み、呼び出しを単純化します。つまり、{anchorTerm seqSugar}`E1 <*> E2` は {anchorTerm seqSugar}`Seq.seq E1 (fun () => E2)` の構文糖衣です。


{anchorName ApplicativeExtendsFunctorOne}`seq` を複数の引数で使えるようにするにあたって重要な特徴があります。それは、Lean での複数の引数を持つ関数が、実際には「残りの引数を待つ別の関数」を返す「単一の引数を持つ関数」であることです。言い換えると、{anchorName ApplicativeExtendsFunctorOne}`seq` の最初の引数が複数の引数を持っている場合、 {anchorName ApplicativeExtendsFunctorOne}`seq` の結果は2個目以降の残りの引数を待っていることになります。例えば、{anchorTerm somePlus}`some Plus.plus` は {anchorTerm somePlus}`Option (Nat → Nat → Nat)` 型を持ちます。ここで引数を一つ与えると、{anchorTerm somePlusFour}`some Plus.plus <*> some 4` となり、型は {anchorTerm somePlusFour}`Option (Nat → Nat)` となります。これ自身も {anchorName ApplicativeExtendsFunctorOne}`seq` と一緒に使えるため、{anchorTerm somePlusFourSeven}`some Plus.plus <*> some 4 <*> some 7` は {anchorTerm somePlusFourSeven}`Option Nat` 型を持ちます。

すべての関手がアプリカティブにはなりません。{anchorName Pair}`Pair` は組み込みの直積型 {anchorName names}`Prod` のようなものです：

```anchor Pair
structure Pair (α β : Type) : Type where
  first : α
  second : β
```
{anchorName ApplicativeExcept}`Except` と同じように、{anchorTerm PairType}`Pair` は {anchorTerm PairType}`Type → Type → Type` 型を持ちます。これは {anchorTerm FunctorPair}`Pair α` が {anchorTerm PairType}`Type → Type` 型を持ち、{anchorName FunctorPair}`Functor` インスタンスの定義が可能であることを意味します：

```anchor FunctorPair
instance : Functor (Pair α) where
  map f x := ⟨x.first, f x.second⟩
```
これは {anchorName FunctorPair}`Functor` の約定に従います。

チェックする2つの特性は {anchorEvalStep checkPairMapId 0}`id <$> Pair.mk x y`{lit}` = `{anchorEvalStep checkPairMapId 2}`Pair.mk x y` と {anchorEvalStep checkPairMapComp1 0}`f <$> g <$> Pair.mk x y`{lit}` = `{anchorEvalStep checkPairMapComp2 0}`(f ∘ g) <$> Pair.mk x y` です。最初の特性は、左辺の評価を逐一評価し、それが右辺の形に評価されることが確認できればOKです：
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

しかし {anchorName ApplicativeExcept}`Applicative` インスタンスを定義しようとしてもうまくいきません。{anchorName Pairpure (show := pure)}`Pair.pure` の定義が必要になります：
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
残念ながら、{anchorName Pairpure2}`α` 型を利用する余地はありません。なぜなら、{anchorName Pairpure2 (show := pure)}`Pair.pure` は {anchorTerm ApplicativePair}`Applicative (Pair α)` のインスタンスを定義するために、{anchorName Pairpure2}`α` として_可能なすべての型_に対して機能する必要がありますが、これは不可能です。極端な話、呼び出し元は {anchorName Pairpure2}`α` を値を全く持たない {anchorName ApplicativePair}`Empty` にすることもあるかもしれないのです。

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
 1. 名前は空であってはならない
 2. 誕生年は非負の数値でなければならない
 3. 誕生年は1900より大きく、かつバリデーションを行った年以下でなければならない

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
この構造体には2つの型パラメータがあります。1つはデータの型を表す暗黙パラメータ {anchorName Subtype}`α` で、もう1つは {anchorName Subtype}`α` に対する述語を表す明示的なパラメータ {anchorName Subtype}`p` です。_述語_（predicate）とは実際の文を生成するために値に置き換えることができる変数を持つ論理的な文です。{ref "overloading-indexing"}[{moduleName}`GetElem` のパラメータ] が検索に用いる添え字が範囲内であることの意味を記述するのはその一例です。{anchorName Subtype}`Subtype` の場合、述語は {anchorName Subtype}`α` の値の中で述語が成り立つ部分集合を切り出します。この構造体の2つのフィールドはそれぞれ {anchorName Subtype}`α` の値と、その値が述語 {anchorName Subtype}`p` を満たす根拠です。Lean は {anchorName Subtype}`Subtype` に対して特別な構文を持っています。{anchorName Subtype}`p` が {anchorTerm Subtype}`α → Prop` 型を持つ場合、{anchorTerm subtypeSugarIn}`Subtype p` 型は {anchorTerm subtypeSugar}`{x : α // p x}` と書くこともできます。型 {anchorName Subtype}`α` が自動的に推論される場合は {anchorTerm subtypeSugar2}`{x // p x}` と書くことさえもできます。

{ref "positive-numbers"}[正の整数を帰納的な型として表現すること] は明快で、プログラムしやすいです。しかし、これには重要な欠点があります。{anchorName names}`Nat` と {anchorName names}`Int` はLeanプログラムにおいては普通の帰納型の構造を持っていますが、コンパイラはこれらを特別に扱い、高速な任意精度の数値ライブラリを使用して実装します。これは後から追加されるユーサ定義型には当てはまりません。しかし、{anchorName names}`Nat` の部分型を0以外の数に制限することで、コンパイル時に0を除きながら効率的な表現を使用することができます：

```anchor FastPos
def FastPos : Type := {x : Nat // x > 0}
```

最も小さい正の整数はもちろん1です。さて、これは帰納型のコンストラクタではなく、角括弧で構成される構造体のインスタンスです。第1引数は基礎となる {anchorName FastPos}`Nat` で、第2引数はその {anchorName FastPos}`Nat` が0より大きいという根拠です：

```anchor one
def one : FastPos := ⟨1, by decide⟩
```
命題 {anchorTerm onep}`1 > 0` は決定可能なので、{tactic}`decide` タクティクが必要な根拠を生成します。{anchorName OfNatFastPos}`OfNat` のインスタンスは {anchorName Pos (module:=Examples.Classes)}`Pos` のインスタンスと非常によく似ていますが、{lit}`n + 1 > 0` という根拠を提供するために短いタクティクによる証明を使う点が異なります：

```anchor OfNatFastPos
instance : OfNat FastPos (n + 1) where
  ofNat := ⟨n + 1, by simp⟩
```
ここで {tactic}`simp` が必要なのは、{tactic}`decide` には具体的な値が必要だからです。しかし、問題の命題は {anchorTerm OfNatFastPosp}`n + 1 > 0` です。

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
 * 構造体の型自体はバリデーションチェックが行われた年をエンコード。そのため {anchorTerm CheckedInputEx}`CheckedInput 2019` は {anchorTerm CheckedInputEx}`CheckedInput 2020` と同じ型ではありません。
 * 誕生年は {anchorName CheckedInput}`String` ではなく {anchorName CheckedInput}`Nat` で表現
 * 名前と誕生年のフィールドの許容される値を制約するために部分型を使用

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

{anchorName Validate}`Validate` は関手です。これに関数をマッピングすることで、{anchorName ApplicativeExcept}`Except` の {anchorName FunctorValidate}`Functor` インスタンスと同じように、成功した値の場合はその値が変換されます：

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

バリデーションエラーによってはほかのチェックが不可能になってしまうケースも存在します。例えば、混乱したユーザが誕生年として数字の代わりに {anchorTerm checkDavidSyzygy}`"syzygy"` と書いた場合、誕生年のフィールドが1900年より大きいかどうかをチェックしても無意味です。数値の許容範囲をチェックすることは、そもそもフィールドに実際に数値が含まれていることを確認した後でのみ意味があります。これは関数 {anchorName ValidateAndThen (show := andThen)}`Validate.andThen` を使って表現することができます：

```anchor ValidateAndThen
def Validate.andThen (val : Validate ε α)
    (next : α → Validate ε β) : Validate ε β :=
  match val with
  | .errors errs => .errors errs
  | .ok x => next x
```
この関数の型シグネチャは {anchorTerm bindType}`Monad` インスタンスの {anchorName bindType}`bind` として使用するのに適していますが、そうしないのにはれっきとした理由があります。それについては {ref "additional-stipulations"}[{anchorName ApplicativeExcept}`Applicative` の約定を説明する節] で説明します。

誕生年が数字であることを確認するには、{anchorTerm CheckedInputEx}`String.Slice.toNat? : String.Slice → Option Nat` という組み込み関数が便利です。先に {anchorName CheckedInputEx}`String.trimAscii` を使って先頭と末尾の空白を除去するととてもユーザフレンドリになります：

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
