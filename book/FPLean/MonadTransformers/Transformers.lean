module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.MonadTransformers.Defs"

#doc (Manual) "モナド組み立てキット" =>
%%%
file := "A-Monad-Construction-Kit"
%%%

{anchorName m}`ReaderT` だけが便利なモナド変換子ではありません。本節では、さらに多くの変換子について説明します。各モナド変換子は以下のように構成されています：
 1. A definition or datatype {anchorName general}`T` that takes a monad as an argument.
    It should have a type like {anchorTerm general}`(Type u → Type v) → Type u → Type v`, though it may accept additional arguments prior to the monad.
 2. A {anchorName general}`Monad` instance for {anchorTerm general}`T m` that relies on an instance of {anchorTerm general}`Monad m`. This enables the transformed monad to be used as a monad.
 3. A {anchorName general}`MonadLift` instance that translates actions of type {anchorTerm general}`m α` into actions of type {anchorTerm general}`T m α`, for arbitrary monads {anchorName general}`m`. This enables actions from the underlying monad to be used in the transformed monad.

Furthermore, the {anchorName general}`Monad` instance for the transformer should obey the contract for {anchorName general}`Monad`, at least if the underlying {anchorName general}`Monad` instance does.
In addition, {anchorTerm general}`monadLift (pure x : m α)` should be equivalent to {anchorTerm general}`pure x` in the transformed monad, and {anchorName general}`monadLift` should distribute over {anchorName MonadStateT}`bind` so that {anchorTerm general}`monadLift (x >>= f : m α)` is the same as {anchorTerm general}`(monadLift x : m α) >>= fun y => monadLift (f y)`.

多くのモナド変換子はさらに {anchorName m}`MonadReader` というスタイルでモナドで利用可能な実際の作用を記述する型クラスを定義しています。これによりコードが柔軟さを増します：インタフェースにのみ依存するプログラムを書くことができるようになり、ベースのモナドに対して特定の変換子によって実装されることが要求されません。型クラスはプログラムが要求を表現するための方法であり、モナド変換子はこれらの要求を満たすための便利なツールです。


# {lit}`OptionT` による失敗
%%%
tag := "OptionT"
%%%

{anchorName OptionExcept}`Option` モナドで表現される失敗と {anchorName M1eval}`Except` モナドで表現される例外はどちらもそれぞれ対応する変換子があります。{anchorName OptionTdef}`Option` の場合、別のモナドに失敗を追加するには、そのモナドが通常なら含んでいる {anchorName OptionTdef}`α` 型ではなく {anchorTerm OptionTdef}`Option α` 型を保持するようにすることで可能です。例えば、{anchorTerm m}`IO (Option α)` はいつも {anchorName m}`α` 型を返すとは限らないような {anchorName m}`IO` アクションを表します。これよりモナド変換子 {anchorName OptionTdef}`OptionT` の定義が導かれます：

```anchor OptionTdef
def OptionT (m : Type u → Type v) (α : Type u) : Type v :=
  m (Option α)
```

実際の {anchorName OptionTdef}`OptionT` の例として、ユーザに質問するプログラムを考えてみましょう。関数 {anchorName getSomeInput}`getSomeInput` は一行の入力を受け取り、その両端から空白を取り除きます。切り取られた入力が空でなければそれを返しますが、空白以外の文字がなければ関数は失敗します：

```anchor getSomeInput
def getSomeInput : OptionT IO String := do
  let input ← (← IO.getStdin).getLine
  let trimmed := input.trimAscii
  if trimmed.isEmpty then
    failure
  else pure trimmed.copy
```
この関数を用いたアプリケーションとして、ユーザの名前と好きなカブトムシの種類を確認するものを作れます：

```anchor UserInfo
structure UserInfo where
  name : String
  favoriteBeetle : String
```
ユーザに入力を求めても、{anchorName m}`IO` だけを使う関数のような冗長さはありません：

```anchor getUserInfo
def getUserInfo : OptionT IO UserInfo := do
  IO.println "What is your name?"
  let name ← getSomeInput
  IO.println "What is your favorite species of beetle?"
  let beetle ← getSomeInput
  pure ⟨name, beetle⟩
```
しかし、この関数は単なる {anchorName m}`IO` ではなく {anchorTerm getSomeInput}`OptionT IO` コンテキストで実行されるため、最初の {anchorName getSomeInput}`getSomeInput` の呼び出しに失敗すると、制御がカブトムシに関する質問に到達せずに {anchorName getUserInfo}`getUserInfo` 全体も失敗します。メインの関数である {anchorName interact}`interact` は純粋な {anchorName m}`IO` のコンテキストで {anchorName interact}`getUserInfo` を呼び出し、これによってその中の {anchorName m}`Option` をパターンマッチすることで呼び出しが成功したか失敗したかチェックすることができます。

```anchor interact
def interact : IO Unit := do
  match ← getUserInfo with
  | none =>
    IO.eprintln "Missing info"
  | some ⟨name, beetle⟩ =>
    IO.println s!"Hello {name}, whose favorite beetle is {beetle}."
```

## The Monad Instance
%%%
tag := "OptionT-monad-instance"
%%%

モナドインスタンスを書いてみると難点が明らかになります。型に基づくと、{anchorName MonadExceptT}`pure` はベースとなるモナド {anchorName firstMonadOptionT}`m` の {anchorName MonadMissingUni}`pure` を {anchorName firstMonadOptionT}`some` と共に使用する必要があります。ちょうど {anchorName m}`Option` の {anchorName firstMonadOptionT}`bind` が最初の引数で分岐し、{anchorName firstMonadOptionT}`none` を伝播するように、{anchorName firstMonadOptionT}`OptionT` の {anchorName firstMonadOptionT}`bind` は最初の引数を構成するモナドアクションを実行し、その結果で分岐して {anchorName firstMonadOptionT}`none` を伝播しなければなりません。この構想に従うと以下の定義が得られますが、Leanはこれを受け入れません：
```anchor firstMonadOptionT
instance [Monad m] : Monad (OptionT m) where
  pure x := pure (some x)
  bind action next := do
    match (← action) with
    | none => pure none
    | some v => next v
```
エラーメッセージには不可解な型の不一致が示されます：
```anchorError firstMonadOptionT
Application type mismatch: The argument
  some x
has type
  Option α✝
but is expected to have type
  α✝
in the application
  pure (some x)
```
問題はLeanが {anchorName firstMonadOptionT}`pure` を使用するにあたって間違った {anchorName firstMonadOptionT}`Monad` インスタンスを選択していることです。同様のエラーは {anchorName firstMonadOptionT}`bind` の定義でも発生します。これに対する1つの解決策は、型注釈を使ってLeanに正しい {anchorName MonadOptionTAnnots}`Monad` インスタンスを教えてあげることです：

```anchor MonadOptionTAnnots
instance [Monad m] : Monad (OptionT m) where
  pure x := (pure (some x) : m (Option _))
  bind action next := (do
    match (← action) with
    | none => pure none
    | some v => next v : m (Option _))
```
この解決策は機能しますが、エレガントではないですし、コードも少々煩雑になります。

別の解決策は、型注釈がLeanを正しいインスタンスに導く関数を定義することです。実は {anchorName OptionTStructure}`OptionT` は構造体として定義することもできます：

```anchor OptionTStructure
structure OptionT (m : Type u → Type v) (α : Type u) : Type v where
  run : m (Option α)
```
This would solve the problem, because the constructor {anchorName OptionTStructuredefs}`OptionT.mk` and the field accessor {anchorName OptionTStructuredefs}`OptionT.run` would guide type class inference to the correct instances.
The downside to doing this is that the resulting code is more complicated, and these structures can make it more difficult to read proofs.
The best of both worlds can be achieved by defining functions that serve the same role as the constructor {anchorName OptionTStructuredefs}`OptionT.mk` and the field {anchorName OptionTStructuredefs}`OptionT.run`, but that work with the direct definition:

```anchor FakeStructOptionT
def OptionT.mk (x : m (Option α)) : OptionT m α := x

def OptionT.run (x : OptionT m α) : m (Option α) := x
```
どちらの関数も入力を変更せずに返しますが、{anchorName FakeStructOptionT}`OptionT` のインタフェースを提示するつもりのコードと、ベースのモナド {anchorName FakeStructOptionT}`m` のインタフェースを提示するつもりのコードとの境界をはっきりさせます。これらの補助関数を使うことで、{anchorName MonadOptionTFakeStruct}`Monad` インスタンスはより読みやすくなります：

```anchor MonadOptionTFakeStruct
instance [Monad m] : Monad (OptionT m) where
  pure x := OptionT.mk (pure (some x))
  bind action next := OptionT.mk do
    match ← action with
    | none => pure none
    | some v => next v
```
ここで、{anchorName FakeStructOptionT}`OptionT.mk` を使うことによって、その引数が {anchorName MonadOptionTFakeStruct}`m` のインタフェースを使用するコードと見做されるべきことが示され、これによってLeanは正しい {anchorName MonadOptionTFakeStruct}`Monad` インスタンスを選択することができます。

After defining the monad instance, it's a good idea to check that the monad contract is satisfied.
The first step is to show that {anchorTerm OptionTFirstLaw}`bind (pure v) f` is the same as {anchorTerm OptionTFirstLaw}`f v`.
Here's the steps:

```anchorEqSteps OptionTFirstLaw
bind (pure v) f
={ /-- Unfolding the definitions of `bind` and `pure` -/
   by simp [bind, pure, OptionT.mk]
}=
OptionT.mk do
  match ← pure (some v) with
  | none => pure none
  | some x => f x
={
/-- Desugaring nested action syntax -/
}=
OptionT.mk do
  let y ← pure (some v)
  match y with
  | none => pure none
  | some x => f x
={
/-- Desugaring `do`-notation -/
by simp only [bind_pure, pure_bind]
}=
OptionT.mk
  (pure (some v) >>= fun y =>
    match y with
    | none => pure none
    | some x => f x)
={
  /-- Using the first monad rule for `m` -/
  by simp [LawfulMonad.pure_bind (m := m)]
}=
OptionT.mk
  (match some v with
   | none => pure none
   | some x => f x)
={
/-- Reduce `match` -/
}=
OptionT.mk (f v)
={
/-- Definition of `OptionT.mk` -/
}=
f v
```

2つ目のルールは {anchorTerm OptionTSecondLaw}`bind w pure` が {anchorName OptionTSecondLaw}`w` に等しいというものです。これを示すために、{anchorName OptionTSecondLaw}`bind` と {anchorName OptionTSecondLaw}`pure` の定義を展開してみましょう：
```anchorTerm OptionTSecondLaw
OptionT.mk do
    match ← w with
    | none => pure none
    | some v => pure (some v)
```
In this pattern match, the result of both cases is the same as the pattern being matched, just with {anchorName OptionTSecondLaw}`pure` around it.
In other words, it is equivalent to {anchorTerm OptionTSecondLaw}`w >>= fun y => pure y`, which is an instance of {anchorName OptionTFirstLaw}`m`'s second monad rule.

最後のルールは {anchorTerm OptionTThirdLaw}`bind (bind v f) g` が {anchorTerm OptionTThirdLaw}`bind v (fun x => bind (f x) g)` と同じというものです。これも {anchorName OptionTThirdLaw}`bind` と {anchorName OptionTSecondLaw}`pure` の定義を展開し、ベースのモナド {anchorName OptionTFirstLaw}`m` に委譲することで同じようにチェックすることができます。

## {lit}`Alternative` インスタンス
%%%
tag := "OptionT-Alternative-instance"
%%%

{anchorName OptionTdef}`OptionT` の便利な使用例として、{anchorName AlternativeOptionT}`Alternative` 型クラスを使用するというものがあります。成功した結果は {anchorName AlternativeOptionT}`pure` によって既に示されており、{anchorName AlternativeOptionT}`Alternative` の {anchorName AlternativeOptionT}`failure` メソッドと {anchorName AlternativeOptionT}`orElse` メソッドによって複数のサブプログラムから最初に成功した結果を返すプログラムを書くことができます：

```anchor AlternativeOptionT
instance [Monad m] : Alternative (OptionT m) where
  failure := OptionT.mk (pure none)
  orElse x y := OptionT.mk do
    match ← x with
    | some result => pure (some result)
    | none => y ()
```


## 持ち上げ
%%%
tag := "OptionT-lifting"
%%%

アクションを {anchorName LiftOptionT}`m` から {anchorTerm LiftOptionT}`OptionT m` に持ち上げるには計算結果を {anchorName LiftOptionT}`some` で囲むだけで良いです：

```anchor LiftOptionT
instance [Monad m] : MonadLift m (OptionT m) where
  monadLift action := OptionT.mk do
    pure (some (← action))
```


# 例外
%%%
tag := "exceptions"
%%%

The monad transformer version of {anchorName ExceptT}`Except` is very similar to the monad transformer version of {anchorName m}`Option`.
Adding exceptions of type {anchorName ExceptT}`ε` to some monadic action of type {anchorTerm ExceptT}`m`{lit}` `{anchorTerm ExceptT}`α` can be accomplished by adding exceptions to {anchorName MonadExcept}`α`, yielding type {anchorTerm ExceptT}`m (Except ε α)`:

```anchor ExceptT
def ExceptT (ε : Type u) (m : Type u → Type v) (α : Type u) : Type v :=
  m (Except ε α)
```
{anchorName OptionTdef}`OptionT` provides {anchorName FakeStructOptionT}`OptionT.mk` and {anchorName FakeStructOptionT}`OptionT.run` functions to guide the type checker towards the correct {anchorName MonadOptionTFakeStruct}`Monad` instances.
This trick is also useful for {anchorName ExceptTFakeStruct}`ExceptT`:

```anchor ExceptTFakeStruct
  def ExceptT.mk {ε α : Type u} (x : m (Except ε α)) : ExceptT ε m α := x

  def ExceptT.run {ε α : Type u} (x : ExceptT ε m α) : m (Except ε α) := x
```
{anchorName MonadExceptT}`ExceptT` の {anchorName MonadExceptT}`Monad` インスタンスも {anchorName MonadOptionTFakeStruct}`OptionT` 版のインスタンスにそっくりです。唯一の違いは {anchorName MonadOptionTFakeStruct}`none` の代わりに特定のエラー値を伝播することです：

```anchor MonadExceptT
instance {ε : Type u} {m : Type u → Type v} [Monad m] :
    Monad (ExceptT ε m) where
  pure x := ExceptT.mk (pure (Except.ok x))
  bind result next := ExceptT.mk do
    match ← result with
    | .error e => pure (.error e)
    | .ok x => next x
```

The type signatures of {anchorName ExceptTFakeStruct}`ExceptT.mk` and {anchorName ExceptTFakeStruct}`ExceptT.run` contain a subtle detail: they annotate the universe levels of {anchorName ExceptTFakeStruct}`α` and {anchorName ExceptTFakeStruct}`ε` explicitly.
If they are not explicitly annotated, then Lean generates a more general type signature in which they have distinct polymorphic universe variables.
However, the definition of {anchorName ExceptTFakeStruct}`ExceptT` expects them to be in the same universe, because they can both be provided as arguments to {anchorName ExceptTFakeStruct}`m`.
This can lead to a problem in the {anchorName MonadStateT}`Monad` instance where the universe level solver fails to find a working solution:

```anchor ExceptTNoUnis
def ExceptT.mk (x : m (Except ε α)) : ExceptT ε m α := x
```
```anchor MonadMissingUni
instance {ε : Type u} {m : Type u → Type v} [Monad m] :
    Monad (ExceptT ε m) where
  pure x := ExceptT.mk (pure (Except.ok x))
  bind result next := ExceptT.mk do
    match (← result) with
    | .error e => pure (.error e)
    | .ok x => next x
```
```anchorError MonadMissingUni
stuck at solving universe constraint
  max ?u.10439 ?u.10440 =?= u
while trying to unify
  ExceptT ε m β✝ : Type v
with
  ExceptT.{max ?u.10440 ?u.10439, v} ε m β✝ : Type v
```
この手のエラーメッセージは通常、制約不足の宇宙変数が原因です。これを診断するのは難しいですが、解析の最初の一歩としてある定義で再利用され、ほかの定義では再利用されていない宇宙変数を探すと良いでしょう。

{anchorName m}`Option` とは異なり、{anchorName m}`Except` データ型は通常、データ構造として使用されることはありません。いつも {anchorName MonadExceptT}`Monad` インスタンスを持った制御構造として使用されます。このことから、{anchorTerm ExceptTLiftExcept}`Except ε` のアクションを {anchorTerm ExceptTLiftExcept}`ExceptT ε m` に持ち上げてベースのモナド {anchorName ExceptTLiftExcept}`m` のアクションのようにすることは合理的でしょう。例外の作用しか持たないアクションはモナド {anchorName ExceptTLiftExcept}`m` からの作用を持つことができないため、{anchorName ExceptTLiftExcept}`Except` のアクションを {anchorName ExceptTLiftExcept}`ExceptT` のアクションに持ち上げるには {anchorName ExceptTLiftExcept}`m` の {anchorName ExceptTLiftExcept}`pure` で包みます：

```anchor ExceptTLiftExcept
instance [Monad m] : MonadLift (Except ε) (ExceptT ε m) where
  monadLift action := ExceptT.mk (pure action)
```
{anchorName ExceptTLiftExcept}`m` のアクションはその中に例外を持たないため、その値を {anchorName MonadExceptT}`Except.ok` で包む必要があります。これは {anchorName various}`Functor` が {anchorName various}`Monad` のスーパークラスであることを利用して実現できます。つまり、関数を任意のモナドの計算結果に適用するために {anchorName various}`Functor.map` を利用します：

```anchor ExceptTLiftM
instance [Monad m] : MonadLift m (ExceptT ε m) where
  monadLift action := ExceptT.mk (.ok <$> action)
```

## 例外の型クラス
%%%
tag := "exceptions-type-classes"
%%%

例外処理は基本的に2つの操作から成り立ちます：例外を投げる機能と例外から回復する機能です。これまでは、この2つの機能はそれぞれ {anchorName m}`Except` のコンストラクタとパターンマッチを使って実現してきました。しかし、これでは例外を使用するプログラムを例外処理作用に限定した実装になってしまいます。型クラスを使用してこれらの操作をキャプチャすることで、例外を使用するプログラムで例外のスローとキャッチをサポートする_任意の_モナドを使うことができるようになります。

例外を投げるには例外を引数として取り、モナドのアクションが要求される任意のコンテキストで可能であるべきです。ここで言う「任意のコンテキスト」は {anchorTerm MonadExcept}`m α` と書くことで型として記述できます。なぜなら任意の型を生成することはできないため、{anchorName MonadExcept}`throw` 操作はプログラム中のその部分から制御を離脱させるようなことをしなければならないからです。例外のキャッチは任意のモナドのアクションと一緒にハンドラを受け入れるべきです。このハンドラは例外からアクションの型に戻る方法を説明するべきです：

```anchor MonadExcept
class MonadExcept (ε : outParam (Type u)) (m : Type v → Type w) where
  throw : ε → m α
  tryCatch : m α → (ε → m α) → m α
```

{anchorName MonadExcept}`MonadExcept` の宇宙レベルは {anchorName ExceptT}`ExceptT` のそれとは異なります。{anchorName ExceptT}`ExceptT` では {anchorName ExceptT}`ε` と {anchorName ExceptT}`α` は同じレベルでしたが、{anchorName MonadExcept}`MonadExcept` ではそのような制限は課しません。これは {anchorName MonadExcept}`MonadExcept` では例外の値を {anchorName MonadExcept}`m` の中に置くことがないからです。この最大限に一般的な宇宙シグネチャから、この定義において {anchorName MonadExcept}`ε` と {anchorName MonadExcept}`α` が完全に独立しているということが認識されます。より一般的であるということは、型クラスがより多様な型に対してインスタンス化できるということです。

{anchorName MonadExcept}`MonadExcept` を使ったプログラムの例として簡単な割り算サービスを考えてみましょう。プログラムは2つのパーツに分けられます：ユーザにエラーハンドリング付きで文字列ベースのフロントエンドと、実際に割り算を行うバックエンドです。フロントエンドとバックエンドはどちらも例外を投げます。前者は不正な入力に対して、後者はゼロ除算エラーに対してです。これらの例外は以下の帰納型で表されます：

```anchor ErrEx
inductive Err where
  | divByZero
  | notANumber : String → Err
```
バックエンドはゼロであるかをチェックし、可能な場合は割り算を実行します：

```anchor divBackend
def divBackend [Monad m] [MonadExcept Err m] (n k : Int) : m Int :=
  if k == 0 then
    throw .divByZero
  else pure (n / k)
```
フロントエンドの補助関数 {anchorName asNumber}`asNumber` は渡された文字列が数値でない場合に例外を発生させます。フロントエンド全体は入力を {anchorName asNumber}`Int` に変換し、バックエンドを呼びつつ例外が発生した際には読みやすい文字列のエラーを返します：

```anchor asNumber
def asNumber [Monad m] [MonadExcept Err m] (s : String) : m Int :=
  match s.toInt? with
  | none => throw (.notANumber s)
  | some i => pure i
```

```anchor divFrontend
def divFrontend [Monad m] [MonadExcept Err m] (n k : String) : m String :=
  tryCatch (do pure (toString (← divBackend (← asNumber n) (← asNumber k))))
    fun
      | .divByZero => pure "Division by zero!"
      | .notANumber s => pure s!"Not a number: \"{s}\""
```
例外のスローとキャッチはよく使われる機能であるため、Leanでは {anchorName divFrontendSugary}`MonadExcept` を使った特別な記法を用意しています。{lit}`+` が {anchorName various}`HAdd.hAdd` の省略形だったように、{kw}`try` と {kw}`catch` は {anchorName MonadExcept}`tryCatch` メソッドの省略形として使用できます：

```anchor divFrontendSugary
def divFrontend [Monad m] [MonadExcept Err m] (n k : String) : m String :=
  try
    pure (toString (← divBackend (← asNumber n) (← asNumber k)))
  catch
    | .divByZero => pure "Division by zero!"
    | .notANumber s => pure s!"Not a number: \"{s}\""
```

In addition to {anchorName m}`Except` and {anchorName ExceptT}`ExceptT`, there are useful {anchorName MonadExcept}`MonadExcept` instances for other types that may not seem like exceptions at first glance.
For example, failure due to {anchorName m}`Option` can be seen as throwing an exception that contains no data whatsoever, so there is an instance of {anchorTerm OptionExcept}`MonadExcept Unit Option` that allows {kw}`try`{lit}` ...`{kw}`catch`{lit}` ...` syntax to be used with {anchorName m}`Option`.

# 状態
%%%
tag := "state-monad"
%%%

あるモナドにて可変状態のシミュレーションを行えるようにするには、そのモナドのアクションが引数として開始状態を受け取り、その結果と一緒に最終状態を返すことでできます。状態モナドの束縛演算子はあるアクションの最終状態を次のアクションへ引数として渡し、プログラム中の状態を縫い合わせます。このパターンはモナド変換子でも表現されます：

```anchor DefStateT
def StateT (σ : Type u)
    (m : Type u → Type v) (α : Type u) : Type (max u v) :=
  σ → m (α × σ)
```


ここでもまた、このモナドのインスタンスは {anchorName State (module := Examples.Monads)}`State` のインスタンスに非常に似ています。唯一の違いは、入力と出力の状態が純粋なコードではなく、ベースのモナドの中で受け渡され、返される点です：

```anchor MonadStateT
instance [Monad m] : Monad (StateT σ m) where
  pure x := fun s => pure (x, s)
  bind result next := fun s => do
    let (v, s') ← result s
    next v s'
```

これに対応する型クラスは {anchorName MonadState}`get` と {anchorName MonadState}`set` メソッドを持ちます。{anchorName MonadState}`get` と {anchorName MonadState}`set` の欠点の一つに、状態を更新する際に間違った状態をあまりにも容易に {anchorName MonadState}`set` できるようにしてしまうというものがあります。これは状態を取得・更新し、更新された状態を保存するという流れがプログラムによっては自然な書き方だからです。例えば、以下のプログラムは文字列中の発音区別のない英語の母音と子音の数をかぞえます：

```anchor countLetters
structure LetterCounts where
  vowels : Nat
  consonants : Nat
deriving Repr

inductive Err where
  | notALetter : Char → Err
deriving Repr

def vowels :=
  let lowerVowels := "aeiuoy"
  lowerVowels ++ lowerVowels.map (·.toUpper)

def consonants :=
  let lowerConsonants := "bcdfghjklmnpqrstvwxz"
  lowerConsonants ++ lowerConsonants.map (·.toUpper )

def countLetters (str : String) : StateT LetterCounts (Except Err) Unit :=
  let rec loop (chars : List Char) := do
    match chars with
    | [] => pure ()
    | c :: cs =>
      let st ← get
      let st' ←
        if c.isAlpha then
          if vowels.contains c then
            pure {st with vowels := st.vowels + 1}
          else if consonants.contains c then
            pure {st with consonants := st.consonants + 1}
          else -- modified or non-English letter
            pure st
        else throw (.notALetter c)
      set st'
      loop cs
  loop str.toList
```
ここで {anchorTerm countLetters}`set st'` の代わりに {lit}`set st` といとも簡単に書き間違えうるのです。大きなプログラムでは、このようなミスは解析の難しいバグにつながる可能性があります。

{anchorName countLetters}`get` の呼び出しにネストしたアクションを使えばこの問題は解決しますが、いつでもこのやり方が通用するわけではありません。例えば、構造体のあるフィールドを別の2つのフィールドをもとに更新する関数を考えます。この場合、{anchorName countLetters}`get` に対するネストされたアクションを別々に2度呼び出す必要があります。Leanのコンパイラは値の参照が1つの場合にのみ有効な最適化を含むため、状態への参照が重複するとコードが著しく遅くなる可能性があります。潜在的なパフォーマンスの問題と潜在的なバグの両方を回避するには、状態の変換に関数を用いる {anchorName countLettersModify}`modify` を使用することで対処できます：

```anchor countLettersModify
def countLetters (str : String) : StateT LetterCounts (Except Err) Unit :=
  let rec loop (chars : List Char) := do
    match chars with
    | [] => pure ()
    | c :: cs =>
      if c.isAlpha then
        if vowels.contains c then
          modify fun st => {st with vowels := st.vowels + 1}
        else if consonants.contains c then
          modify fun st => {st with consonants := st.consonants + 1}
        else -- modified or non-English letter
          pure ()
      else throw (.notALetter c)
      loop cs
  loop str.toList
```
この型クラスは {anchorName modify}`modify` に似た {anchorName modify}`modifyGet` という関数を持っており、これは戻り値の計算と古い状態の変換の両方を一度に行うことができます。この関数は最初の要素が戻り値で2番目の要素が新しい状態であるペアを返します；{anchorName modify}`modify` は {anchorName modify}`Unit` のコンストラクタを {anchorName modify}`modifyGet` で使われているこのペアにただ追加しただけの関数です：

```anchor modify
def modify [MonadState σ m] (f : σ → σ) : m Unit :=
  modifyGet fun s => ((), f s)
```

{anchorName MonadState}`MonadState` の定義は以下の通りです：

```anchor MonadState
class MonadState (σ : outParam (Type u)) (m : Type u → Type v) :
    Type (max (u+1) v) where
  get : m σ
  set : σ → m PUnit
  modifyGet : (σ → α × σ) → m α
```
{anchorName MonadState}`PUnit` は {anchorName modify}`Unit` 型を宇宙多相にして {anchorTerm MonadState}`Type` の代わりに {anchorTerm MonadState}`Type u` にできるようにしたものです。{anchorName MonadState}`modifyGet` には {anchorName MonadState}`get` と {anchorName MonadState}`set` を用いたデフォルト実装を利用することも可能ですが、その場合はそもそも {anchorName MonadState}`modifyGet` を便利にするための最適化が働かないためデフォルト実装は役に立ちません。

# {lit}`Of` クラスと {lit}`The` 関数
%%%
tag := "of-and-the"
%%%

ここまで見てきた、{anchorName MonadExcept}`MonadExcept` の例外の型や、{anchorName MonadState}`MonadState` の状態の型のように追加の情報を受け取るモナドの型クラスはすべてこの追加情報の型を出力パラメータとして保持していました。単純なプログラムであれば、{anchorName MonadStateT}`StateT` ・{anchorName m}`ReaderT` ・{anchorName ExceptT}`ExceptT` からどれか1つを組み合わせたモナドは状態の型、環境の型、例外の型のうちどれか1つしか持たないため一般的に利用しやすいです。しかし、モナドが複雑になってくると複数の状態やエラーの型を含むようになります。この場合、出力パラメータを用いると同じ {kw}`do` ブロックで両方の状態をターゲットにすることができなくなります。

このような場合のために、追加の情報を出力パラメータとしない追加の型クラスがあります。これらの型クラスでは名前に {lit}`Of` という単語を使っています。例えば、{anchorName getTheType}`MonadStateOf` は {anchorName MonadState}`MonadState` に似ていますが、{anchorName MonadState}`outParam` 修飾子を持ちません：

Instead of an {anchorName MonadState}`outParam`, these classes use a {anchorName various}`semiOutParam` for their respective state, environment, or exception types.
Like an {anchorName MonadState}`outParam`, a {anchorName various}`semiOutParam` is not required be known before Lean begins the process of searching for an instance.
However, there is an important difference: {anchorName MonadState}`outParam`s are ignored during the search for an instance, and as a result they are truly outputs.
If an {anchorName MonadState}`outParam` is known prior to the search, then Lean merely checks that the result of the search is the same as what was known.
On the other hand, a {anchorName various}`semiOutParam` that is known prior to the start of the search can be used to narrow down candidates, just like an input parameter.

When a state monad's state type is an {anchorName MonadState}`outParam`, then each monad can have at most one type of state.
This is convenient, because it improves type inference: the state type can be inferred in more circumstances.
This is also inconvenient, because a monad built from multiple uses of {anchorName countLetters}`StateT` cannot provide a useful {anchorName modify}`MonadState` instance.
Using {anchorName modifyTheType}`MonadStateOf`, however, causes Lean to take the state type into account when it is available to select which instance to use, so one monad may provide multiple types of state.
The downside of this is that the resulting instance may not be the one that was intended when the state type has not been specified explicitly enough, which can lead to confusing error messages.

Similarly, there are versions of the type class methods that accept the type of the extra information as an _explicit_, rather than implicit, argument.
For {anchorName modifyTheType}`MonadStateOf`, there are {anchorTerm getTheType}`getThe` with type
```anchorTerm getTheType
(σ : Type u) → {m : Type u → Type v} → [MonadStateOf σ m] → m σ
```
and {anchorTerm modifyTheType}`modifyThe` with type
```anchorTerm modifyTheType
(σ : Type u) → {m : Type u → Type v} → [MonadStateOf σ m] → (σ → σ) → m PUnit
```
{lit}`setThe` が無いのは、新しい状態の型だけでそれを包む状態のモナド変換として何を使うかを決定できるからです。

Leanの標準ライブラリには {lit}`Of` バージョンのインスタンスで定義された {lit}`Of` なしバージョンのインスタンスが存在します。言い換えると {lit}`Of` バージョンを実装すると、両方の実装が得られます。一般的には、{lit}`Of` バージョンを実装し、それからそのクラスの {lit}`Of` なしバージョンを使ってプログラムをまず書き、出力パラメータが煩わしくなってきたところで {lit}`Of` バージョンに移行すると良いでしょう。

# 変換子と {lit}`Id`
%%%
tag := "transformers-and-Id"
%%%

恒等モナド {anchorName various}`Id` は何の作用も持たないモナドで、何らかの理由でモナドが要求されるものの実際にはモナドとしての性質が不要な場合に用いられます。{anchorName various}`Id` のもう一つの使い方は、モナド変換子のスタックの一番下に置くことです。例えば、{anchorTerm StateTDoubleB}`StateT σ Id` は {anchorTerm set (module:=Examples.Monads)}`State σ` と同じように動作します。


# 演習問題
%%%
tag := "monad-transformer-exercises"
%%%

## モナドの約定
%%%
tag := none
%%%

紙と鉛筆を使って、本節の各モナド変換子についてモナド変換子のルールが満たされていることをチェックしてください。

## ロギング変換子
%%%
tag := none
%%%

{anchorName WithLog (module:=Examples.Monads)}`WithLog` のモナド変換子を定義してください。また対応する型クラス {lit}`MonadWithLog` を定義し、ロギングと例外を組み合わせたプログラムを書いてください。

## ファイル数のカウント
%%%
tag := none
%%%

{lit}`doug` のモナドを {anchorName MonadStateT}`StateT` に変更して、確認したディレクトリとファイルの数をカウントするようにしてください。実行の最後には以下のようなレポートを表示してください：
```
  Viewed 38 files in 5 directories.
```
