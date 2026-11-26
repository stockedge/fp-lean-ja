module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Monads.Class"

#doc (Manual) "モナド型クラス" =>
%%%
tag := "monad-type-class"
file := "The-Monad-Type-Class"
%%%

:::paragraph
モナドの型ごとに {lit}`ok` や {lit}`andThen` のような演算子を導入する代わりに、Lean標準ライブラリにはそれらをオーバーロードできる型クラスがあるため、同じ演算子を_任意の_モナドに使うことができます。モナドには {lit}`ok` と {lit}`andThen` に相当する2つの演算があります：

```anchor FakeMonad
class Monad (m : Type → Type) where
  pure : α → m α
  bind : m α → (α → m β) → m β
```
この定義は実態より若干簡略化されています。Leanのライブラリにおける実際の定義はもう少し複雑ですが、それは後程紹介しましょう。
:::

:::paragraph
{anchorName MonadOptionExcept}`Option` と {anchorTerm MonadOptionExcept}`Except ε` の {anchorName MonadOptionExcept}`Monad` インスタンスは、それぞれの {lit}`andThen` 演算を適合させることで作成できます：

```anchor MonadOptionExcept
instance : Monad Option where
  pure x := some x
  bind opt next :=
    match opt with
    | none => none
    | some x => next x

instance : Monad (Except ε) where
  pure x := Except.ok x
  bind attempt next :=
    match attempt with
    | Except.error e => Except.error e
    | Except.ok x => next x
```
:::

:::paragraph
例として出した {lit}`firstThirdFifthSeventh` は {anchorTerm Names}`Option α` と {anchorTerm Names}`Except String α` の戻り値型に対して個別に定義されていました。しかし今やこの関数を_任意の_モナドに多相的に定義することができます。ただし、別のモナドによる異なる実装では結果を見つけることができないかもしれないため、引数としてルックアップ関数が必要です。例で出した {lit}`~~>` と同じ役割を果たしていた {anchorName FakeMonad}`bind` の中置バージョンは {lit}`>>=` です。

```anchor firstThirdFifthSeventhMonad
def firstThirdFifthSeventh [Monad m] (lookup : List α → Nat → m α)
    (xs : List α) : m (α × α × α × α) :=
  lookup xs 0 >>= fun first =>
  lookup xs 2 >>= fun third =>
  lookup xs 4 >>= fun fifth =>
  lookup xs 6 >>= fun seventh =>
  pure (first, third, fifth, seventh)
```
:::

:::paragraph
この {anchorName firstThirdFifthSeventhMonad}`firstThirdFifthSeventh` の実装は、のろい哺乳類と速い鳥の名前のリストを例として {moduleName}`Option` について利用することが可能です：

```anchor animals
def slowMammals : List String :=
  ["Three-toed sloth", "Slow loris"]

def fastBirds : List String := [
  "Peregrine falcon",
  "Saker falcon",
  "Golden eagle",
  "Gray-headed albatross",
  "Spur-winged goose",
  "Swift",
  "Anna's hummingbird"
]
```
```anchor noneSlow
#eval firstThirdFifthSeventh (fun xs i => xs[i]?) slowMammals
```
```anchorInfo noneSlow
none
```
```anchor someFast
#eval firstThirdFifthSeventh (fun xs i => xs[i]?) fastBirds
```
```anchorInfo someFast
some ("Peregrine falcon", "Golden eagle", "Spur-winged goose", "Anna's hummingbird")
```
:::

:::paragraph
{anchorName getOrExcept}`Except` のルックアップ関数 {lit}`get` をもう少し実態に即したものに名称変更することで、先ほどと全く同じ {anchorName firstThirdFifthSeventhMonad}`firstThirdFifthSeventh` の実装を {anchorName getOrExcept}`Except` についても使うことができます：

```anchor getOrExcept
def getOrExcept (xs : List α) (i : Nat) : Except String α :=
  match xs[i]? with
  | none =>
    Except.error s!"Index {i} not found (maximum is {xs.length - 1})"
  | some x =>
    Except.ok x
```
```anchor errorSlow
#eval firstThirdFifthSeventh getOrExcept slowMammals
```
```anchorInfo errorSlow
Except.error "Index 2 not found (maximum is 1)"
```
```anchor okFast
#eval firstThirdFifthSeventh getOrExcept fastBirds
```
```anchorInfo okFast
Except.ok ("Peregrine falcon", "Golden eagle", "Spur-winged goose", "Anna's hummingbird")
```
{anchorName firstThirdFifthSeventhMonad}`m` が {anchorName firstThirdFifthSeventhMonad}`Monad` インスタンスを持っていなければならないということは、{lit}`>>=` と {anchorName firstThirdFifthSeventhMonad}`pure` 演算が利用できるということを意味します。
:::

# 良く使われるモナドの演算
%%%
tag := "monad-class-polymorphism"
%%%

:::paragraph
実に多くの型がモナドであるため、_任意の_モナドに対して多相性を持つ関数は非常に強力です。例えば、関数 {anchorName mapM}`mapM` はモナド用の {anchorName Names (show:=map)}`Functor.map` で、{anchorName mapM}`Monad` を使って関数を適用した結果を順番に並べたり組み合わせたりします：

```anchor mapM
def mapM [Monad m] (f : α → m β) : List α → m (List β)
  | [] => pure []
  | x :: xs =>
    f x >>= fun hd =>
    mapM f xs >>= fun tl =>
    pure (hd :: tl)
```
関数 {anchorName mapM}`f` の戻り値の型によって、どの {anchorName mapM}`Monad` インスタンスを使うかが決まります。つまり、{anchorName mapM}`mapM` はログを生成する関数や失敗する可能性のある関数、可変状態を使用する関数などのどれにでも使用することができるのです。{anchorName mapM}`f` の型が利用可能な作用を決定するため、API設計者はその作用を厳密に制御することができます。
:::

:::paragraph
{ref "numbering-tree-nodes"}[本章の導入] で説明したように、{anchorTerm StateEx}`State σ α` という型は {anchorName StateEx}`σ` 型の可変変数を使用し、{anchorName StateEx}`α` 型の値を返すプログラムを表します。これらのプログラムは、実際には初期状態から値と最終状態のペアへの関数です。{anchorName StateMonad}`Monad` クラスは引数がただの型であることを求めます。つまり、それは {anchorTerm StateEx}`Type → Type` であることを要求されます。したがって {anchorName StateMonad}`State` のインスタンスは状態の型 {anchorName StateMonad}`σ` を指定しておく必要があり、これがインスタンスのパラメータになることを意味します：

```anchor StateMonad
instance : Monad (State σ) where
  pure x := fun s => (s, x)
  bind first next :=
    fun s =>
      let (s', x) := first s
      next x s'
```
これは {anchorName StateMonad}`bind` を使って {anchorName StateEx}`get` と {anchorName StateEx}`set` を連続して呼び出している間において状態の型を変更できないことを意味し、ステートフルな計算の規則として理にかなっています。{anchorName increment}`increment` 演算子は保存された状態を指定された量だけ増価させ、古い値を返します：

```anchor increment
def increment (howMuch : Int) : State Int Int :=
  get >>= fun i =>
  set (i + howMuch) >>= fun () =>
  pure i
```
:::

:::paragraph
{anchorName mapMincrementOut}`mapM` を {anchorName mapMincrementOut}`increment` と一緒に使うと、リスト内の要素の合計を計算するプログラムになります。より具体的には、可変変数には最終的な合計が格納され、戻り値のリストには実行中の各合計が格納されます。言い換えると、{anchorTerm mapMincrement}`mapM increment` は {anchorTerm mapMincrement}`List Int → State Int (List Int)` 型を持ち、{anchorName StateMonad}`State` の定義を展開すると {anchorTerm mapMincrement2}`List Int → Int → (Int × List Int)` が得られます。これらは引数として合計の初期値を引数に取り、これは {anchorTerm mapMincrementOut}`0` でなければなりません：
```anchor mapMincrementOut
#eval mapM increment [1, 2, 3, 4, 5] 0
```
```anchorInfo mapMincrementOut
(15, [0, 1, 3, 6, 10])
```
:::

:::paragraph
{ref "logging"}[ロギングの作用] は{anchorName MonadWriter}`WithLog` を使って表現することができました。{anchorName StateEx}`State` と同様に、その {anchorName MonadWriter}`Monad` インスタンスはログに記録されているデータの型に対して多相的です：

```anchor MonadWriter
instance : Monad (WithLog logged) where
  pure x := {log := [], val := x}
  bind result next :=
    let {log := thisOut, val := thisRes} := result
    let {log := nextOut, val := nextRes} := next thisRes
    {log := thisOut ++ nextOut, val := nextRes}
```
:::

:::paragraph
{anchorName saveIfEven}`saveIfEven` は偶数についてログを出力して、引数について何もせずに返却する関数です：

```anchor saveIfEven
def saveIfEven (i : Int) : WithLog Int Int :=
  (if isEven i then
    save i
   else pure ()) >>= fun () =>
  pure i
```
この関数を {anchorName mapMsaveIfEven}`mapM` と一緒に使うと、偶数についてのログと変更されていないリストがペアになった結果が得られます：
```anchor mapMsaveIfEven
#eval mapM saveIfEven [1, 2, 3, 4, 5]
```
```anchorInfo mapMsaveIfEven
{ log := [2, 4], val := [1, 2, 3, 4, 5] }
```
:::


# 恒等モナド
%%%
tag := "Id-monad"
%%%

モナドは失敗、例外、ロギングなどの作用を持つプログラムをデータや関数として明示的に表現します。しかし、柔軟性のためにモナドを使用するように設計されたAPIに対して、時にはエンコードされた作用を必要としない利用者もいます。{deftech}_恒等モナド_（identity monad）は作用を持たないモナドです。これを使うと、純粋なコードをモナド API で使用できます：

```anchor IdMonad
def Id (t : Type) : Type := t

instance : Monad Id where
  pure x := x
  bind x f := f x
```
{anchorName IdMonad}`pure` の型は {anchorTerm IdMore}`α → Id α` であるべきですが、{anchorTerm IdMore}`Id α` はただの {anchorTerm IdMore}`α` に簡約されます。同様に、{anchorName IdMonad}`bind` の型は {anchorTerm IdMore}`α → (α → Id β) → Id β` であるべきです。これは {anchorTerm IdMore}`α → (α → β) → β` に簡約されるため、2番目の引数を1番目の引数に適用して結果を求めることができます。

:::paragraph
恒等関手を使うことで、{anchorName mapMId}`mapM` は {anchorName Names (show:=map)}`Functor.map` と同じものになりますが、このように呼ぶにあたって、Lean は意図したモナドが {anchorName mapMId}`Id` であることのヒントを要求します：
```anchor mapMId
def numbers := mapM (m := Id) (do return · + 1) [1, 2, 3, 4, 5]
```
型がどのモナドを使用するかについての具体的なヒントを提供しない文脈で {anchorName mapMIdId}`mapM` を使用すると、「インスタンス問題のスタック」というメッセージが表示されます：
```anchor mapMIdId
def numbers := mapM (do return · + 1) [1, 2, 3, 4, 5]
```
```anchorError mapMIdId
typeclass instance problem is stuck
  Pure ?m.6

Note: Lean will not try to resolve this typeclass instance problem because the type argument to `Pure` is a metavariable. This argument must be fully determined before Lean will try to resolve the typeclass.

Hint: Adding type annotations and supplying implicit arguments to functions can give Lean more information for typeclass resolution. For example, if you have a variable `x` that you intend to be a `Nat`, but Lean reports it as having an unresolved type like `?m`, replacing `x` with `(x : Nat)` can get typeclass resolution un-stuck.
```
:::

# モナドの約定
%%%
tag := "monad-contract"
%%%

{anchorName MonadContract}`BEq` と {anchorName MonadContract}`Hashable` のインスタンスのすべてのペアが等しい2つの値が同じハッシュ値を持つことを保証しなければならないように、{anchorName MonadContract}`Monad` のインスタンスにも従うべき約定が存在します。まず、{anchorName MonadContract}`pure` は {anchorName MonadContract}`bind` の左単位でなければなりません。つまり、{anchorTerm MonadContract}`bind (pure v) f` は {anchorTerm MonadContract}`f v` と同じでなければなりません。次に、{anchorName MonadContract}`pure` は {anchorName MonadContract}`bind` の右単位でもあるべきで、{anchorTerm MonadContract}`bind v pure` は {anchorName MonadContract2}`v` と同じとなります。最後に、{anchorName MonadContract}`bind` は結合的であるべきで、{anchorTerm MonadContract}`bind (bind v f) g` は {anchorTerm MonadContract}`bind v (fun x => bind (f x) g)` と同じです。

この約定はより一般的に作用を持つプログラムに期待される特性を規定しています。{anchorName MonadContract}`pure` は作用を持たないため、{anchorName MonadContract}`bind` で作用を続けても結果は変わらないはずです。{anchorName MonadContract}`bind` の結合性は、基本的に物事が起こっている順序が保たれていれば、処理の実行順番自体はどう行っても問題ないことを言っています。

# 演習問題
%%%
tag := "monad-class-exercises"
%%%

## 木へのマッピング
%%%
tag := none
%%%

:::paragraph
関数 {anchorName ex1}`BinTree.mapM` を定義してください。リストの {anchorName mapM}`mapM` と同様に、この関数は木の各データ要素に行きがけ順でモナド関数を適用する必要があります。型シグネチャは以下のようになります：
```anchorTerm ex1
def BinTree.mapM [Monad m] (f : α → m β) : BinTree α → m (BinTree β)
```
:::

## Optionモナドの約定
%%%
tag := none
%%%

:::paragraph
まず {anchorName badOptionMonad}`Option` の {anchorName badOptionMonad}`Monad` インスタンスがモナドの約定を満たすことへの根拠を書き出してください。次に、以下のインスタンスを考えてみましょう：
```anchor badOptionMonad
instance : Monad Option where
  pure x := some x
  bind opt next := none
```
どちらのメソッドも正しい型です。ではなぜこのインスタンスはモナドの約定を破っているのでしょうか？
:::
