module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.FunctorApplicativeMonad"

#doc (Manual) "アプリカティブ関手の約定" =>
%%%
tag := "applicative-laws"
file := "The-Applicative-Contract"
%%%

{anchorName ApplicativeLaws}`Functor` や {anchorName ApplicativeLaws}`Monad` 、{anchorName SizedCreature}`BEq` と {anchorName MonstrousAssistantMore}`Hashable` を実装した型と同じように、{anchorName ApplicativeLaws}`Applicative` にはすべてのインスタンスで順守すべきルールがあります。

アプリカティブ関手は以下の4つのルールに従わなければなりません：
1. It should respect identity, so {anchorTerm ApplicativeLaws}`pure id <*> v = v`
2. It should respect function composition, so {anchorTerm ApplicativeLaws}`pure (· ∘ ·) <*> u <*> v <*> w = u <*> (v <*> w)`
3. Sequencing pure operations should be a no-op, so {anchorTerm ApplicativeLaws}`pure f <*> pure x`{lit}` = `{anchorTerm ApplicativeLaws}`pure (f x)`
4. The ordering of pure operations doesn't matter, so {anchorTerm ApplicativeLaws}`u <*> pure x = pure (fun f => f x) <*> u`

これらを {anchorTerm ApplicativeOption}`Applicative Option` のインスタンスでチェックするには、まず {anchorName ApplicativeLaws}`pure` を {anchorName ApplicativeOption}`some` に展開します。

最初のルールは {anchorTerm ApplicativeOptionLaws1}`some id <*> v = v` です。{anchorName ApplicativeOption}`Option` の {anchorName fakeSeq}`seq` の定義によると、これは {anchorTerm ApplicativeOptionLaws1}`id <$> v = v` と同じであり、この式はすでにチェック済みの {anchorName ApplicativeLaws}`Functor` についてのルールのひとつです。

2つ目のルールは {anchorTerm ApplicativeOptionLaws2}`some (· ∘ ·) <*> u <*> v <*> w = u <*> (v <*> w)` です。もし {anchorName ApplicativeOptionLaws2}`u` 、{anchorName ApplicativeOptionLaws2}`v` 、{anchorName ApplicativeOptionLaws2}`w` のいずれかが {anchorName ApplicativeOption}`none` であれば、両辺は {anchorName ApplicativeOption}`none` になり、式が成り立ちます。そこで {anchorName ApplicativeOptionLaws2}`u` は {anchorTerm OptionHomomorphism1}`some f` 、{anchorName ApplicativeOptionLaws2}`v` は {anchorTerm OptionHomomorphism1}`some g` 、{anchorName ApplicativeOptionLaws2}`w` は {anchorTerm OptionHomomorphism1}`some x` であることを仮定すると、この式は {anchorTerm OptionHomomorphism}`some (· ∘ ·) <*> some f <*> some g <*> some x = some f <*> (some g <*> some x)` であることと等しくなります。両辺を評価すると、同じ結果が得られます：
```anchorEvalSteps OptionHomomorphism1
some (· ∘ ·) <*> some f <*> some g <*> some x
===>
some (f ∘ ·) <*> some g <*> some x
===>
some (f ∘ g) <*> some x
===>
some ((f ∘ g) x)
===>
some (f (g x))
```
```anchorEvalSteps OptionHomomorphism2
some f <*> (some g <*> some x)
===>
some f <*> (some (g x))
===>
some (f (g x))
```

3つ目のルールは、{anchorName fakeSeq}`seq` の定義から直接導かれます：
```anchorEvalSteps OptionPureSeq
some f <*> some x
===>
f <$> some x
===>
some (f x)
```

4つ目のケースでは {anchorName ApplicativeLaws}`u` を {anchorTerm OptionPureSeq}`some f` と仮定します。というのも、もし {anchorName AlternativeOption}`none` であれば、等式の両辺は {anchorName AlternativeOption}`none` になるからです。{anchorTerm OptionPureSeq}`some f <*> some x` は {anchorTerm OptionPureSeq}`some (f x)` へ直接評価され、{anchorTerm OptionPureSeq2}`some (fun g => g x) <*> some f` も同じ式へ評価されます。


# すべてのアプリカティブ関手は関手
%%%
tag := "applicatives-are-functors"
%%%

{anchorName ApplicativeMap}`map` を定義するには、{anchorName ApplicativeMap}`Applicative` の2つの演算子で事足ります：

```anchor ApplicativeMap
def map [Applicative f] (g : α → β) (x : f α) : f β :=
  pure g <*> x
```

ただし、これは {anchorName ApplicativeLaws}`Applicative` の約定が {anchorName ApplicativeLaws}`Functor` の約定を保証している場合にのみ {anchorName ApplicativeLaws}`Functor` の実装に使うことができます。{anchorName ApplicativeLaws}`Functor` の最初のルールは {anchorTerm AppToFunTerms}`id <$> x = x` で、これは {anchorName ApplicativeLaws}`Applicative` の最初のルールから直接導かれます。{anchorName ApplicativeLaws}`Functor` の2番目のルールは {anchorTerm AppToFunTerms}`map (f ∘ g) x = map f (map g x)` です。ここで {anchorName AppToFunTerms}`map` の定義を展開すると {anchorTerm AppToFunTerms}`pure (f ∘ g) <*> x = pure f <*> (pure g <*> x)` となります。pure演算の連続は何も起こらないというルールを使えば、左辺は {anchorTerm AppToFunTerms}`pure (· ∘ ·) <*> pure f <*> pure g <*> x` と書き換えることができます。これはアプリカティブ関手が関数の合成に配慮するというルールの一例です。

以上から {anchorName ApplicativeMap}`Applicative` の定義が {anchorName ApplicativeLaws}`Functor` を継承したものであることが正当化され、{anchorName ApplicativeExtendsFunctorOne}`pure` と {anchorName ApplicativeExtendsFunctorOne}`seq` の観点から {anchorTerm ApplicativeExtendsFunctorOne}`map` のデフォルト定義が与えられます：

```anchor ApplicativeExtendsFunctorOne
class Applicative (f : Type → Type) extends Functor f where
  pure : α → f α
  seq : f (α → β) → (Unit → f α) → f β
  map g x := seq (pure g) (fun () => x)
```

# すべてのモナドはアプリカティブ関手
%%%
tag :="monads-are-applicative"
%%%

{anchorName MonadExtends}`Monad` のインスタンスにはもうすでに {anchorName MonadSeq}`pure` の実装が必須でした。これに {anchorName MonadExtends}`bind` を用いれば、{anchorName MonadSeq}`seq` の定義には十分足ります：

```anchor MonadSeq
def seq [Monad m] (f : m (α → β)) (x : Unit → m α) : m β := do
  let g ← f
  let y ← x ()
  pure (g y)
```
繰り返しになりますが、{anchorName MonadSeq}`Monad` の約定から {anchorName MonadExtends}`Applicative` の約定が導かれることをチェックすることで、{anchorName MonadSeq}`Monad` が {anchorName MonadExtends}`Applicative` を継承していれば上記を {anchorTerm MonadExtends}`seq` のデフォルト定義として使うことができます。

この節の残りは、この {anchorName MonadExtends}`bind` に基づく {anchorTerm MonadExtends}`seq` の実装が実際に {anchorName MonadExtends}`Applicative` の約定を満たすという議論からなります。関数型プログラミングの素晴らしい点の1つは、このような論証が {ref "evaluating"}[式の評価に関する最初の節]　にある評価ルールなどを使って、鉛筆で紙の上に書くことができることです。こうした議論を読みながら操作の意味を考えることは理解の助けになり得ます。

{kw}`do` 記法の代わりに、{lit}`>>=` を明示的に使うことで {anchorName MonadSeqDesugar}`Monad` ルールを適用しやすくなります：

```anchor MonadSeqDesugar
def seq [Monad m] (f : m (α → β)) (x : Unit → m α) : m β :=
  f >>= fun g =>
  x () >>= fun y =>
  pure (g y)
```


この定義が恒等性に配慮していることを確認するには {anchorTerm mSeqRespIdInit}`seq (pure id) (fun () => v) = v` をチェックします。左辺は {anchorTerm mSeqRespIdInit}`pure id >>= fun g => (fun () => v) () >>= fun y => pure (g y)` と等価です。真ん中の単位関数はすぐに取り除くことができ、{anchorTerm mSeqRespIdInit}`pure id >>= fun g => v >>= fun y => pure (g y)` となります。{anchorName mSeqRespIdInit}`pure` が {anchorTerm mSeqRespIdInit}`>>=` の左単位であることを利用すると、これは {anchorTerm mSeqRespIdInit}`v >>= fun y => pure (id y)` と同じであり、{anchorTerm mSeqRespIdInit}`v >>= fun y => pure y` となります。{anchorTerm mSeqRespIdInit}`fun x => f x` は {anchorName mSeqRespIdInit}`f` と同じであるため、これは {anchorTerm mSeqRespIdInit}`v >>= pure` と等しく、{anchorName mSeqRespIdInit}`pure` が {anchorTerm mSeqRespIdInit}`>>=` の右単位であることを利用して {anchorName mSeqRespIdInit}`v` を得ることができます。

This kind of informal reasoning can be made easier to read with a bit of reformatting.
In the following chart, read “{lit}`EXPR1 ={ REASON }= EXPR2`” as “{lit}`EXPR1` is the same as {lit}`EXPR2` because {lit}`REASON`”:

```anchorEqSteps mSeqRespId
pure id >>= fun g => v >>= fun y => pure (g y)
={
/-- `pure` is a left identity of `>>=` -/
by simp [LawfulMonad.pure_bind]
}=
v >>= fun y => pure (id y)
={
/-- Reduce the call to `id` -/
}=
v >>= fun y => pure y
={
/-- `fun x => f x` is the same as `f` -/
by
  have {α β } {f : α → β} : (fun x => f x) = (f) := rfl
  rfl
}=
v >>= pure
={
/-- `pure` is a right identity of `>>=` -/
by simp
}=
v
```



To check that it respects function composition, check that {anchorTerm ApplicativeLaws}`pure (· ∘ ·) <*> u <*> v <*> w = u <*> (v <*> w)`.
The first step is to replace {lit}`<*>` with this definition of {anchorName MonadSeqDesugar}`seq`.
After that, a (somewhat long) series of steps that use the identity and associativity rules from the {anchorName ApplicativeLaws}`Monad` contract is enough to get from one to the other:
```anchorEqSteps mSeqRespComp
seq (seq (seq (pure (· ∘ ·)) (fun _ => u))
      (fun _ => v))
  (fun _ => w)
={
/-- Definition of `seq` -/
}=
((pure (· ∘ ·) >>= fun f =>
   u >>= fun x =>
   pure (f x)) >>= fun g =>
  v >>= fun y =>
  pure (g y)) >>= fun h =>
 w >>= fun z =>
 pure (h z)
={
/-- `pure` is a left identity of `>>=` -/
by simp only [LawfulMonad.pure_bind]
}=
((u >>= fun x =>
   pure (x ∘ ·)) >>= fun g =>
   v >>= fun y =>
  pure (g y)) >>= fun h =>
 w >>= fun z =>
 pure (h z)
={
/-- Insertion of parentheses for clarity -/
}=
((u >>= fun x =>
   pure (x ∘ ·)) >>= (fun g =>
   v >>= fun y =>
  pure (g y))) >>= fun h =>
 w >>= fun z =>
 pure (h z)
={
/-- Associativity of `>>=` -/
by simp only [LawfulMonad.bind_assoc]
}=
(u >>= fun x =>
  pure (x ∘ ·) >>= fun g =>
 v  >>= fun y => pure (g y)) >>= fun h =>
 w >>= fun z =>
 pure (h z)
={
/-- `pure` is a left identity of `>>=` -/
by simp only [LawfulMonad.pure_bind]
}=
(u >>= fun x =>
  v >>= fun y =>
  pure (x ∘ y)) >>= fun h =>
 w >>= fun z =>
 pure (h z)
={
/-- Associativity of `>>=` -/
by simp only [LawfulMonad.bind_assoc]
}=
u >>= fun x =>
v >>= fun y =>
pure (x ∘ y) >>= fun h =>
w >>= fun z =>
pure (h z)
={
/-- `pure` is a left identity of `>>=` -/
by simp [bind_pure_comp]; rfl
}=
u >>= fun x =>
v >>= fun y =>
w >>= fun z =>
pure ((x ∘ y) z)
={
/-- Definition of function composition -/
}=
u >>= fun x =>
v >>= fun y =>
w >>= fun z =>
pure (x (y z))
={
/--
Time to start moving backwards!
`pure` is a left identity of `>>=`
-/
by simp
}=
u >>= fun x =>
v >>= fun y =>
w >>= fun z =>
pure (y z) >>= fun q =>
pure (x q)
={
/-- Associativity of `>>=` -/
by simp
}=
u >>= fun x =>
v >>= fun y =>
 (w >>= fun p =>
  pure (y p)) >>= fun q =>
 pure (x q)
={
/-- Associativity of `>>=` -/
by simp
}=
u >>= fun x =>
 (v >>= fun y =>
  w >>= fun q =>
  pure (y q)) >>= fun z =>
 pure (x z)
={
/-- This includes the definition of `seq` -/
}=
u >>= fun x =>
seq v (fun () => w) >>= fun q =>
pure (x q)
={
/-- This also includes the definition of `seq` -/
}=
seq u (fun () => seq v (fun () => w))
```


To check that sequencing pure operations is a no-op:
```anchorEqSteps mSeqPureNoOp
seq (pure f) (fun () => pure x)
={
/-- Replacing `seq` with its definition -/
}=
pure f >>= fun g =>
pure x >>= fun y =>
pure (g y)
={
/-- `pure` is a left identity of `>>=` -/
by simp
}=
pure f >>= fun g =>
pure (g x)
={
/-- `pure` is a left identity of `>>=` -/
by simp
}=
pure (f x)
```


And finally, to check that the ordering of pure operations doesn't matter:
```anchorEqSteps mSeqPureNoOrder
seq u (fun () => pure x)
={
/-- Definition of `seq` -/
}=
u >>= fun f =>
pure x >>= fun y =>
pure (f y)
={
/-- `pure` is a left identity of `>>=` -/
by simp
}=
u >>= fun f =>
pure (f x)
={
/-- Clever replacement of one expression by an equivalent one that makes the rule match -/
}=
u >>= fun f =>
pure ((fun g => g x) f)
={
/-- `pure` is a left identity of `>>=` -/
by simp [LawfulMonad.pure_bind]
}=
pure (fun g => g x) >>= fun h =>
u >>= fun f =>
pure (h f)
={
/-- Definition of `seq` -/
}=
seq (pure (fun f => f x)) (fun () => u)
```


以上から {anchorName ApplicativeLaws}`Monad` の定義が {anchorName ApplicativeLaws}`Applicative` を継承していることが正当化され、{anchorTerm MonadExtends}`seq` のデフォルト定義を持ちます：

```anchor MonadExtends
class Monad (m : Type → Type) extends Applicative m where
  bind : m α → (α → m β) → m β
  seq f x :=
    bind f fun g =>
    bind (x ()) fun y =>
    pure (g y)
```
{anchorName MonadExtends}`Applicative` の固有のデフォルト定義の {anchorTerm ApplicativeExtendsFunctorOne}`map` はすべての {anchorName MonadExtends}`Monad` インスタンスが自動的に {anchorName MonadExtends}`Applicative` と {anchorName ApplicativeExtendsFunctorOne}`Functor` のインスタンスを生成することを意味します。

# 追加の条項
%%%
tag := "additional-stipulations"
%%%

それぞれの型クラスに関連付けられた個々の約定を順守することに加えて、{anchorName ApplicativeLaws}`Functor` と {anchorName ApplicativeLaws}`Applicative` 、{anchorName ApplicativeLaws}`Monad` を組み合わせた実装はこれらのデフォルトの実装と同等に動作する必要があります。言い換えると、{anchorName ApplicativeLaws}`Applicative` と {anchorName ApplicativeLaws}`Monad` インスタンスの両方を提供する型は、{anchorName MonadSeq}`Monad` インスタンスがデフォルトの実装として生成するバージョンと異なる動作をする {anchorTerm MonadExtends}`seq` の実装を持つべきではありません。これは多相関数をリファクタリングして {lit}`>>=` を等価な {lit}`<*>` に置き換えたり、{lit}`<*>` を等価な {lit}`>>=` に置き換えたりする場合があるため重要です。このリファクタリングによって、このコードを使用するプログラムの意味が変わることはあってはなりません。

このルールは、前節においてなぜ {anchorName ValidateAndThen}`Validate.andThen` を {anchorName ApplicativeLaws}`Monad` インスタンスの {anchorName MonadExtends}`bind` の実装に使ってはいけないのかを説明します。この関数自体はモナドの約定に従います。しかし、{anchorTerm MonadExtends}`seq` を実装するために使用した場合、その動作は {anchorTerm MonadExtends}`seq` 自体と同等になりません。両者の違いを見るために、エラーを返す2つの計算を例にとってみましょう。2つのエラーを返すべきケースの例から始めると、1つは関数をバリデーションした結果（これは関数に先に渡された引数によるものでも同様に発生します）、もう1つは引数のバリデーションによるものです：

```anchor counterexample
def notFun : Validate String (Nat → String) :=
  .errors { head := "First error", tail := [] }

def notArg : Validate String Nat :=
  .errors { head := "Second error", tail := [] }
```

これらを {anchorName Validate}`Validate` の {anchorName ApplicativeValidate}`Applicative` インスタンスの {lit}`<*>` のバージョンと組み合わせると、両方のエラーがユーザに報告されます：
```anchorEvalSteps realSeq
notFun <*> notArg
===>
match notFun with
| .ok g => g <$> notArg
| .errors errs =>
  match notArg with
  | .ok _ => .errors errs
  | .errors errs' => .errors (errs ++ errs')
===>
match notArg with
| .ok _ =>
  .errors { head := "First error", tail := [] }
| .errors errs' =>
  .errors ({ head := "First error", tail := [] } ++ errs')
===>
.errors
  ({ head := "First error", tail := [] } ++
   { head := "Second error", tail := []})
===>
.errors {
  head := "First error",
  tail := ["Second error"]
}
```

一方で {lit}`>>=` で実装されていた {anchorName MonadSeqDesugar}`seq` のバージョンを、ここでは {anchorName fakeSeq}`andThen` に書き換えて使用すると、最初のエラーしか利用できません：
```anchorEvalSteps fakeSeq
seq notFun (fun () => notArg)
===>
notFun.andThen fun g =>
notArg.andThen fun y =>
pure (g y)
===>
match notFun with
| .errors errs => .errors errs
| .ok val =>
  (fun g =>
    notArg.andThen fun y =>
    pure (g y)) val
===>
.errors { head := "First error", tail := [] }
```
