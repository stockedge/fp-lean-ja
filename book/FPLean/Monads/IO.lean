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
{anchorName printEStateM}`EST` モナドはエラーと状態の両方を保持しています。つまり {anchorName names}`Except` と {anchorName State (module := Examples.Monads)}`State` を組み合わせたようなものです。このモナドは {anchorName printEStateMResult}`EST.Out` という別の型を使って定義されています：
```anchor printEStateM
#print EST
```
```anchorInfo printEStateM
def EST : Type → Type → Type → Type :=
fun ε σ α => Void σ → EST.Out ε σ α
```
言い換えると、{anchorTerm EStateMNames}`EST ε σ α` 型を持つプログラムは初期状態として {anchorName EStateMNames}`σ` を受け取り、戻り値として {anchorTerm EStateMNames}`EST.Out ε σ α` を返す関数です。状態は {anchorName VoidSigma}`Void` 型でラップされています。これはコンパイルされたコードから値を消去する内部プリミティブであり、{anchorTerm VoidSigma}`Void σ` の表現は {anchorName save (module:=Examples.Monads)}`Unit` と同じです。

{anchorName EStateMNames}`EST.Out` の定義は {anchorName names}`Except` とよく似ており、正常終了とエラーそれぞれに対して1つずつコンストラクタがあります：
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
{anchorTerm Except (module:=Examples.Monads)}`Except ε α` と同様に、{anchorName names (show := ok)}`EST.Out.ok` コンストラクタには {anchorName Except (module:=Examples.Monads)}`α` 型の結果が、{anchorName names (show := error)}`EST.Out.error` コンストラクタには {anchorName Except (module:=Examples.Monads)}`ε` 型の例外が含まれます。{anchorName names}`Except` とは異なり、どちらのコンストラクタにも計算の最終状態を示す状態のフィールドが追加されています。

{anchorTerm names}`EST ε σ` の {anchorName names}`Monad` インスタンスを定義するには {anchorName names}`pure` と {anchorName names}`bind` が必要です。{anchorName State (module:=Examples.Monads)}`State` と同様に、{anchorName names}`EST` の {anchorName names}`pure` の実装は初期状態を受け取り、それを変更せずに返却します。これも {anchorName names}`Except` と同様に、{anchorName names (show := ok)}`EST.Out.ok` コンストラクタに引数を入れて返却します：
```anchor printEStateMpure
#print EST.pure
```
```anchorInfo printEStateMpure
protected def EST.pure : {α ε σ : Type} → α → EST ε σ α :=
fun {α ε σ} a s => EST.Out.ok a s
```
{kw}`protected` は {anchorName names}`EST` 名前空間がオープンされていても、呼び出す際には {anchorName printEStateMpure}`EST.pure` とフルネームを使う必要があることを意味します。

同様に、{anchorName names}`EST` の {anchorName names}`bind` は初期状態を引数に取ります。この初期状態は最初のアクションに渡されます。そして {anchorName names}`Except` の {anchorName names}`bind` と同様に、結果がエラーかどうかのチェックを行います。もしエラーであれば、そのエラーがそのまま返却され、{anchorName names}`bind` の第2引数は未使用のままとなります。結果が成功だった場合は、2番目の引数は戻り値と結果の状態の両方に適用されます。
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

全宇宙はコンピュータのメモリに収まらないため、アクション間で取りまわされる世界は単なる表現にすぎません。世界のトークンが再利用されない限り、表現は安全です。{anchorTerm RealWorld}`IO.RealWorld` 型は自明なプリミティブ型であり、{anchorName VoidSigma}`Void` の内部でのみ使われるため、表現を一切必要としません。
