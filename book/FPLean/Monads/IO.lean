module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Monads.IO"

#doc (Manual) "IOモナド" =>
%%%
tag := "io-monad"
file := "The-IO-Monad"
%%%

モナドとしての {anchorName names}`IO` は2つの観点から理解することができます。これは {ref "running-a-program"}[プログラムの実行] の節で説明したとおりです。それぞれの観点から、{anchorName names}`IO` における {anchorName names}`pure` と {anchorName names}`bind` の意味の理解が促進されます。

最初の観点では、{anchorName names}`IO` アクションはLeanのランタイムシステム（RTS）に対する命令として捉えられていました。その命令は、例えば「このファイル記述子から文字列を読み込み、その文字列で純粋なLeanコードを再度呼んでください」などのようなものです。この観点は_外部的な_もので、オペレーティングシステム側からプログラムを見ています。この場合、{anchorName names}`pure` は {anchorName names}`IO` アクションであり、RTSにいかなる作用も要求しません。また、{anchorName names}`bind` はRTSに対して、まず潜在的に作用を持つ操作を実行し、その結果得られた値で残りのプログラムを呼び出すように指示します。

2つ目の観点では、{anchorName names}`IO` アクションは世界全体を変換すると考えられます。{anchorName names}`IO` アクション自体は純粋です。というのもこれは一意な世界を引数として受け取り、変更後の世界を返すからです。この観点は_内部的な_もので、Leanの内部での {anchorName names}`IO` の表現方法に一致します。Leanにおいて世界はトークンとして表現され、{anchorName names}`IO` モナドは各トークンが正確に一度だけ利用されるように構造化されています。

これがどのように動作するかを知るためには、定義を1つずつはがしていくことが有用です。{kw}`#print` コマンドはLeanのデータ型と定義の内部を明らかにします。例えば、
```anchor printNat
#print Nat
```
は以下の結果となります。
```anchorInfo printNat
inductive Nat : Type
number of parameters: 0
constructors:
Nat.zero : Nat
Nat.succ : Nat → Nat
```
また、
```anchor printStringToLower
#print String.toLower
```
は以下の結果となります。
```anchorInfo printStringToLower
def String.toLower : String → String :=
fun s => String.map Char.toLower s
```

{kw}`#print` の出力にはこの本でまだ紹介されていないLeanの特徴が含まれることが時折あります。例えば、
```anchor printListHeadHuh
#print List.head?
```
は以下を出力します。
```anchorInfo printListHeadHuh
def List.head?.{u} : {α : Type u} → List α → Option α :=
fun {α} x =>
  match x with
  | [] => none
  | a :: tail => some a
```
ここで、上記の定義名の後ろに {lit}`.{u}` が含まれ、また型に対してただの {anchorTerm names}`Type` ではなく {anchorTerm names}`Type u` と注釈されています。これについては今のところ無視して問題ありません。

{anchorName names}`IO` の定義を表示すると、思ったより単純な構造で定義されていることがわかります：
```anchor printIO
#print IO
```
```anchorInfo printIO
@[reducible] def IO : Type → Type :=
EIO IO.Error
```
{anchorName printIOError}`IO.Error` は {anchorName names}`IO` アクションが投げる可能性のあるすべてのエラーを表します：
```anchor printIOError
#print IO.Error
```
```anchorInfo printIOError
inductive IO.Error : Type
number of parameters: 0
constructors:
IO.Error.alreadyExists : Option String → UInt32 → String → IO.Error
IO.Error.otherError : UInt32 → String → IO.Error
IO.Error.resourceBusy : UInt32 → String → IO.Error
IO.Error.resourceVanished : UInt32 → String → IO.Error
IO.Error.unsupportedOperation : UInt32 → String → IO.Error
IO.Error.hardwareFault : UInt32 → String → IO.Error
IO.Error.unsatisfiedConstraints : UInt32 → String → IO.Error
IO.Error.illegalOperation : UInt32 → String → IO.Error
IO.Error.protocolError : UInt32 → String → IO.Error
IO.Error.timeExpired : UInt32 → String → IO.Error
IO.Error.interrupted : String → UInt32 → String → IO.Error
IO.Error.noFileOrDirectory : String → UInt32 → String → IO.Error
IO.Error.invalidArgument : Option String → UInt32 → String → IO.Error
IO.Error.permissionDenied : Option String → UInt32 → String → IO.Error
IO.Error.resourceExhausted : Option String → UInt32 → String → IO.Error
IO.Error.inappropriateType : Option String → UInt32 → String → IO.Error
IO.Error.noSuchThing : Option String → UInt32 → String → IO.Error
IO.Error.unexpectedEof : IO.Error
IO.Error.userError : String → IO.Error
```
{anchorTerm names}`EIO ε α` は、{anchorName names}`ε` 型のエラーで終了するか、{anchorName names}`α` 型の値で成功するかのどちらかになる {anchorName names}`IO` アクションを表します。つまり、{anchorTerm names}`Except ε` と同じように {anchorName names}`IO` モナドにもエラー処理と例外を定義することができます。

さらに展開をはがすと、{anchorName names}`EIO` もまたとてもシンプルな構造で定義されています：
```anchor printEIO
#print EIO
```
```anchorInfo printEIO
def EIO : Type → Type → Type :=
fun ε α => EST ε IO.RealWorld α
```
The {anchorName printEStateM}`EST` monad includes both errors and state—it's similar to a combination of {anchorName names}`Except` and {anchorName State (module := Examples.Monads)}`State`.
It is defined using another type, {anchorName printEStateMResult}`EST.Out`:
```anchor printEStateM
#print EST
```
```anchorInfo printEStateM
def EST : Type → Type → Type → Type :=
fun ε σ α => Void σ → EST.Out ε σ α
```
In other words, a program with type {anchorTerm EStateMNames}`EST ε σ α` is a function that accepts an initial state of type {anchorName EStateMNames}`σ` and returns an {anchorTerm EStateMNames}`EST.Out ε σ α`.
The state is wrapped in the type {anchorName VoidSigma}`Void`, which is an internal primitive that causes a value to be erased from compiled code; {anchorTerm VoidSigma}`Void σ` has the same representation as {anchorName save (module:=Examples.Monads)}`Unit`.

{anchorName EStateMNames}`EST.Out` is very much like the definition of {anchorName names}`Except`, with one constructor that indicates a successful termination and one constructor that indicates an error:
```anchor printEStateMResult
#print EST.Out
```
```anchorInfo printEStateMResult
inductive EST.Out : Type → Type → Type → Type
number of parameters: 3
constructors:
EST.Out.ok : {ε σ α : Type} → α → Void σ → EST.Out ε σ α
EST.Out.error : {ε σ α : Type} → ε → Void σ → EST.Out ε σ α
```
Just like {anchorTerm Except (module:=Examples.Monads)}`Except ε α`, the {anchorName names (show := ok)}`EST.Out.ok` constructor includes a result of type {anchorName Except (module:=Examples.Monads)}`α`, and the {anchorName names (show := error)}`EST.Out.error` constructor includes an exception of type {anchorName Except (module:=Examples.Monads)}`ε`.
Unlike {anchorName names}`Except`, both constructors have an additional state field that includes the final state of the computation.

The {anchorName names}`Monad` instance for {anchorTerm names}`EST ε σ` requires {anchorName names}`pure` and {anchorName names}`bind`.
Just as with {anchorName State (module:=Examples.Monads)}`State`, the implementation of {anchorName names}`pure` for {anchorName names}`EST` accepts an initial state and returns it unchanged, and just as with {anchorName names}`Except`, it returns its argument in the {anchorName names (show := ok)}`EST.Out.ok` constructor:
```anchor printEStateMpure
#print EST.pure
```
```anchorInfo printEStateMpure
protected def EST.pure : {α ε σ : Type} → α → EST ε σ α :=
fun {α ε σ} a s => EST.Out.ok a s
```
{kw}`protected` means that the full name {anchorName printEStateMpure}`EST.pure` is needed even if the {anchorName names}`EST` namespace has been opened.

Similarly, {anchorName names}`bind` for {anchorName names}`EST` takes an initial state as an argument.
It passes this initial state to its first action.
Like {anchorName names}`bind` for {anchorName names}`Except`, it then checks whether the result is an error.
If so, the error is returned unchanged and the second argument to {anchorName names}`bind` remains unused.
If the result was a success, then the second argument is applied to both the returned value and to the resulting state.
```anchor printEStateMbind
#print EST.bind
```
```anchorInfo printEStateMbind
protected def EST.bind : {ε σ α β : Type} → EST ε σ α → (α → EST ε σ β) → EST ε σ β :=
fun {ε σ α β} x f s =>
  match x s with
  | EST.Out.ok a s => f a s
  | EST.Out.error e s => EST.Out.error e s
```

これらをすべてまとめると、{anchorName names}`IO` は状態とエラーを同時に追跡するモナドということになります。利用可能なエラーのあつまりは、{anchorName printIOError}`IO.Error` というデータ型によって与えられ、これはプログラム中に起こりうる様々なエラーを記述するコンストラクタを持ちます。状態は {anchorTerm RealWorld}`IO.RealWorld` という実世界を表すデータ型です。それぞれの基本的な {anchorName names}`IO` アクションはこの実世界を受け取り、エラーまたは結果と対になった別の実世界を返します。{anchorName names}`IO` では、{anchorName names}`pure` は世界を変更せずに返しますが、{anchorName names}`bind` はアクションから次のアクションに変更された世界を渡します。

Because the entire universe doesn't fit in a computer's memory, the world being passed around is just a representation.
So long as world tokens are not re-used, the representation is safe.
The type {anchorTerm RealWorld}`IO.RealWorld` is a trivial primitive type that does not need any representation at all, because it is only used inside of {anchorName VoidSigma}`Void`.
