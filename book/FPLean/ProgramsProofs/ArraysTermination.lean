module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.ProgramsProofs.Arrays"

#doc (Manual) "配列と関数の停止" =>
%%%
tag := "array-termination"
file := "Arrays-and-Termination"
%%%

効率的なコードを書くためには、適切なデータ構造を選択することが重要です。連結リストには利点があります：アプリケーションによっては、リストの末尾を共有できることが非常に重要な場合もあります。しかし、可変長のシーケンシャルなデータコレクションを使用する場合、メモリのオーバーヘッドが少なく、局所性にも優れた配列の方が大体の場合において適しています。

しかし、配列はリストに対して2つの欠点を持っています：
 1. Arrays are accessed through indexing, rather than by pattern matching, which imposes {ref "props-proofs-indexing"}[proof obligations] in order to maintain safety.
 2. A loop that processes an entire array from left to right is a tail-recursive function, but it does not have an argument that decreases on each call.

配列を効果的に使うには、配列のインデックスが範囲内にあることをLeanに証明する方法と、配列のインデックスが配列のサイズに到達した際にプログラムが終了することの証明の方法を知る必要があります。これらはどちらも命題の等式ではなく、不等式の命題を使って表現されます。

# 不等式
%%%
tag := "inequality"
%%%

型によって順序の概念が異なるため、不等式は {anchorName ordSugarClasses (module := Examples.Classes)}`LE` と {anchorName ordSugarClasses (module := Examples.Classes)}`LT` と呼ばれる2つの型クラスによって管理されています。{ref "equality-and-ordering"}[標準型クラス] の節での表は、これらのクラスが以下の構文とどのように関係しているかを説明します：

:::table +header
*
  * Expression
  * Desugaring
  * Class Name

*
  * {anchorTerm ltDesugar (module := Examples.Classes)}`x < y`
  * {anchorTerm ltDesugar (module := Examples.Classes)}`LT.lt x y`
  * {anchorName ordSugarClasses (module := Examples.Classes)}`LT`

*
  * {anchorTerm leDesugar (module := Examples.Classes)}`x ≤ y`
  * {anchorTerm leDesugar (module := Examples.Classes)}`LE.le x y`
  * {anchorName ordSugarClasses (module := Examples.Classes)}`LE`

*
  * {anchorTerm gtDesugar (module := Examples.Classes)}`x > y`
  * {anchorTerm gtDesugar (module := Examples.Classes)}`LT.lt y x`
  * {anchorName ordSugarClasses (module := Examples.Classes)}`LT`

*
  * {anchorTerm geDesugar (module := Examples.Classes)}`x ≥ y`
  * {anchorTerm geDesugar (module := Examples.Classes)}`LE.le y x`
  * {anchorName ordSugarClasses (module := Examples.Classes)}`LE`

:::

言い換えると、ある型において {anchorTerm ltDesugar (module:=Examples.Classes)}`<` と {anchorTerm leDesugar (module:=Examples.Classes)}`≤` 演算子の意味をカスタマイズすることができ、{anchorTerm gtDesugar (module:=Examples.Classes)}`>` と {anchorTerm geDesugar (module:=Examples.Classes)}`≥` は {anchorTerm ltDesugar (module:=Examples.Classes)}`<` と {anchorTerm leDesugar (module:=Examples.Classes)}`≤` から意味を派生させることができます。クラス {anchorName ordSugarClasses (module := Examples.Classes)}`LT` と {anchorName ordSugarClasses (module := Examples.Classes)}`LE` は {anchorName CoeBoolProp (module:=Examples.Classes)}`Bool` 値ではなく命題を返すメソッドを持ちます：

```anchor less
class LE (α : Type u) where
  le : α → α → Prop

class LT (α : Type u) where
  lt : α → α → Prop
```

{anchorName LENat}`LE` の {anchorName LENat}`Nat` についてのインスタンスは {anchorName LENat}`Nat.le` に委譲されています：

```anchor LENat
instance : LE Nat where
  le := Nat.le
```
{anchorName LENat}`Nat.le` を定義するにはまだ紹介していないLeanの特徴が必要です：帰納的に定義された関係です。

## 帰納的に定義された命題・述語・関係
%%%
tag := "inductive-props"
%%%

{anchorName LENat}`Nat.le` is an _inductively-defined relation_.
Just as {kw}`inductive` can be used to create new datatypes, it can be used to create new propositions.
When a proposition takes an argument, it is referred to as a _predicate_ that may be true for some, but not all, potential arguments.
Propositions that take multiple arguments are called _relations_.

帰納的に定義された命題の各コンストラクタは、その命題を証明するための方法です。言い換えれば、命題の宣言はそれが真であることを証明する様々な形式を記述しています。1つのコンストラクタを持つ引数のない命題の証明は非常に簡単です：

```anchor EasyToProve
inductive EasyToProve : Prop where
  | heresTheProof : EasyToProve
```
この証明は以下のコンストラクタから構成されます：

```anchor fairlyEasy
theorem fairlyEasy : EasyToProve := by
  constructor
```
命題 {anchorName True}`True` もまた簡単に証明できますが、実は {anchorName EasyToProve}`EasyToProve` と同じように定義されています：

```anchor True
inductive True : Prop where
  | intro : True
```

引数を取らない帰納的に定義された命題は帰納的に定義されたデータ型よりは面白みに欠けます。というのもデータはそれ自体の正しさに興味があるからです。例えば自然数 {anchorTerm IsThree}`3` と {lit}`35` は異なりますし、ピザを3枚注文して、30分後に35枚届いたら腹が立つでしょう。命題のコンストラクタはその命題が真になりうる方法を記述していますが、命題が証明されてしまえば、_どの_コンストラクタが使われたかを知る必要はありません。これが {anchorTerm IsThree}`Prop` の宇宙で興味深い帰納的に定義される型のほとんどが引数を取る理由です。

:::paragraph
帰納的に定義された述語 {anchorName IsThree}`IsThree` はその引数が3であることを示します：

```anchor IsThree
inductive IsThree : Nat → Prop where
  | isThree : IsThree 3
```
ここで使用されるメカニズムは {ref "column-pointers"}[{moduleName (module := Examples.DependentTypes.DB)}`HasCol` のような添字族] と同様ですが、結果として得られる型は利用可能なデータではなく証明可能な命題です。
:::

この述語を使って、3が本当に3であることを証明できます：

```anchor threeIsThree
theorem three_is_three : IsThree 3 := by
  constructor
```
同様に、{anchorName IsFive}`IsFive` は引数が {anchorTerm IsFive}`5` であることを示す述語です：

```anchor IsFive
inductive IsFive : Nat → Prop where
  | isFive : IsFive 5
```

もしある数値が3であるなら、これに2を加えると結果は5になるはずです。これは定理の文として表すことができます：
```anchor threePlusTwoFive0
theorem three_plus_two_five : IsThree n → IsFive (n + 2) := by
  skip
```
結果のゴールは関数型を持ちます：
```anchorError threePlusTwoFive0
unsolved goals
n : Nat
⊢ IsThree n → IsFive (n + 2)
```
そのため、{anchorTerm threePlusTwoFive1}`intro` タクティクによって引数を仮定に変換できます：
```anchor threePlusTwoFive1
theorem three_plus_two_five : IsThree n → IsFive (n + 2) := by
  intro three
```
```anchorError threePlusTwoFive1
unsolved goals
n : Nat
three : IsThree n
⊢ IsFive (n + 2)
```
{anchorName threePlusTwoFive1a}`n` が3であるという仮定を使って、{anchorName threePlusTwoFive1a}`IsFive` のコンストラクタを使って証明を完成させることができるはずです：
```anchor threePlusTwoFive1a
theorem three_plus_two_five : IsThree n → IsFive (n + 2) := by
  intro three
  constructor
```
しかし、これはエラーになります：
```anchorError threePlusTwoFive1a
Tactic `constructor` failed: no applicable constructor found

n : Nat
three : IsThree n
⊢ IsFive (n + 2)
```
このエラーは {anchorTerm threePlusTwoFive2}`n + 2` が {anchorTerm IsFive}`5` と定義上等しくないために起こります。通常の関数定義では、仮定 {anchorName threePlusTwoFive2}`three` への依存パターンマッチによって {anchorName threePlusTwoFive2}`n` を {anchorTerm threeIsThree}`3` に絞り込むことができます。依存パターンマッチに相当するタクティクは {anchorTerm threePlusTwoFive2}`cases` で、これは {kw}`induction` と似た構文を持っています：
```anchor threePlusTwoFive2
theorem three_plus_two_five : IsThree n → IsFive (n + 2) := by
  intro three
  cases three with
  | isThree => skip
```
これによって得られるケースにおいて {anchorName threePlusTwoFive2}`n` は {anchorTerm IsThree}`3` に絞り込まれます：
```anchorError threePlusTwoFive2
unsolved goals
case isThree
⊢ IsFive (3 + 2)
```
{anchorTerm various}`3 + 2` は {anchorTerm IsFive}`5` に定義上等しいため、これでこのコンストラクタを適用可能です：

```anchor threePlusTwoFive3
theorem three_plus_two_five : IsThree n → IsFive (n + 2) := by
  intro three
  cases three with
  | isThree => constructor
```

標準的な偽についての命題 {anchorName various}`False` はコンストラクタを持ちません。これによって偽を証明するために直接根拠を提供することは不可能になっています。{anchorName various}`False` の根拠を提供する唯一の方法は、仮定自体が不可能である場合です。これは {kw}`nomatch` を使って、到達不可能であることが型システムによってわかっているコードをマークすることができることと同様です。{ref "connectives"}[証明に関する最初の幕間] で説明したように、否定 {anchorTerm various}`Not A` は {anchorTerm various}`A → False` の略です。{anchorTerm various}`Not A` は {anchorTerm various}`¬A` と書くこともできます。

4は3ではありません：
```anchor fourNotThree0
theorem four_is_not_three : ¬ IsThree 4 := by
  skip
```
証明の初期のゴールは {anchorName fourNotThree1}`Not` を含みます：
```anchorError fourNotThree0
unsolved goals
⊢ ¬IsThree 4
```
The fact that it's actually a function type can be exposed using {anchorTerm fourNotThree1}`unfold`:
```anchor fourNotThree1
theorem four_is_not_three : ¬ IsThree 4 := by
  unfold Not
```
```anchorError fourNotThree1
unsolved goals
⊢ IsThree 4 → False
```
Because the goal is a function type, {anchorTerm fourNotThree2}`intro` can be used to convert the argument into an assumption.
There is no need to keep {anchorTerm fourNotThree1}`unfold`, as {anchorTerm fourNotThree2}`intro` can unfold the definition of {anchorName fourNotThree1}`Not` itself:
```anchor fourNotThree2
theorem four_is_not_three : ¬ IsThree 4 := by
  intro h
```
```anchorError fourNotThree2
unsolved goals
h : IsThree 4
⊢ False
```
この証明では、{anchorTerm fourNotThreeDone}`cases` タクティクによってゴールが即座に解決されます：

```anchor fourNotThreeDone
theorem four_is_not_three : ¬ IsThree 4 := by
  intro h
  cases h
```
{anchorTerm otherEx (module:=Examples.DependentTypes)}`Vect String 2` のパターンマッチに {anchorName otherEx (module:=Examples.DependentTypes)}`Vect.nil` のケースを含める必要がないように、{anchorTerm fourNotThreeDone}`IsThree 4` のケースによる証明に {anchorName IsThree}`isThree` のケースを含める必要はありません。

## 整数の不等式
%%%
tag := "inequality-of-natural-numbers"
%%%

{anchorName NatLe}`Nat.le` の定義にはパラメータと添字が含まれます：

```anchor NatLe
inductive Nat.le (n : Nat) : Nat → Prop
  | refl : Nat.le n n
  | step : Nat.le n m → Nat.le n (m + 1)
```
パラメータ {anchorName NatLe}`n` は小さい方の数であり、添字は {anchorName NatLe}`n` 以上となるはずの数です。両方の数値が等しい場合は {anchorName NatLe}`refl` コンストラクタを使用し、添字が {anchorName NatLe}`n` より大きい場合は {anchorName NatLe}`step` コンストラクタを使用します。

From the perspective of evidence, a proof that $`n \leq k` consists of finding some number $`d` such that $`n + d = m`.
In Lean, the proof then consists of a {anchorName leNames}`Nat.le.refl` constructor wrapped by $`d` instances of {anchorName leNames}`Nat.le.step`.
Each {anchorName NatLe}`step` constructor adds one to its index argument, so $`d` {anchorName NatLe}`step` constructors adds $`d` to the larger number.
For example, evidence that four is less than or equal to seven consists of three {anchorName NatLe}`step`s around a {anchorName NatLe}`refl`:

```anchor four_le_seven
theorem four_le_seven : 4 ≤ 7 :=
  open Nat.le in
  step (step (step refl))
```

未満関係は左の数字に1を足すことで定義されます：

```anchor NatLt
def Nat.lt (n m : Nat) : Prop :=
  Nat.le (n + 1) m

instance : LT Nat where
  lt := Nat.lt
```
4が7未満であるという根拠は {anchorName four_lt_seven}`refl` の周りにある2つの {anchorName four_lt_seven}`step` で構成されます：

```anchor four_lt_seven
theorem four_lt_seven : 4 < 7 :=
  open Nat.le in
  step (step refl)
```
これは {anchorTerm four_lt_seven}`4 < 7` が {anchorTerm four_lt_seven_alt}`5 ≤ 7` と等しい訳です。

# 停止性の証明
%%%
tag := "proving-termination"
%%%

関数 {anchorName ArrayMap}`Array.map` は配列を関数で変換し、入力配列の各要素に関数を適用した結果を含んだ新しい配列を返します。これを末尾再帰関数として書くと、出力配列をアキュムレータに渡すような関数に委譲するといういつものパターンになります。アキュムレータは空の配列で初期化されます。アキュムレータを渡す補助関数は配列の現在のインデックスを追跡する引数を取り、これは {anchorTerm ArrayMap}`0` から始まります：

```anchor ArrayMap
def Array.map (f : α → β) (arr : Array α) : Array β :=
  arrayMapHelper f arr Array.empty 0
```

補助関数は各繰り返しにて、インデックスがまだ範囲内にあるかどうかをチェックする必要があります。もし範囲内であれば、変換された要素をアキュムレータの最後に追加し、インデックスを {anchorTerm mapHelperIndexIssue}`1` だけ加算して再度ループする必要があります。そうでない場合は終了してアキュムレータを返します。このコードの初期実装ではLeanが配列のインデックスが有効であることを証明できないため失敗します：
```anchor mapHelperIndexIssue
def arrayMapHelper (f : α → β) (arr : Array α)
    (soFar : Array β) (i : Nat) : Array β :=
  if i < arr.size then
    arrayMapHelper f arr (soFar.push (f arr[i])) (i + 1)
  else soFar
```
```anchorError mapHelperIndexIssue
failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
α : Type ?u.1811
β : Type ?u.1814
f : α → β
arr : Array α
soFar : Array β
i : Nat
⊢ i < arr.size
```
しかし、この条件式ではすでに配列のインデックスの有効性が要求する正確な条件（すなわち {anchorTerm arrayMapHelperTermIssue}`i < arr.size` ）をチェックしています。{kw}`if` に名前を追加することで、配列のインデックスのタクティクが使用できる仮定が追加されるため、問題は解決します：

```anchor arrayMapHelperTermIssue
def arrayMapHelper (f : α → β) (arr : Array α)
    (soFar : Array β) (i : Nat) : Array β :=
  if inBounds : i < arr.size then
    arrayMapHelper f arr (soFar.push (f arr[i])) (i + 1)
  else soFar
```
Lean accepts the modified program, even though the recursive call is not made on an argument to one of the input constructors.
In fact, both the accumulator and the index grow, rather than shrinking.

Behind the scenes, Lean's proof automation constructs a termination proof.
Reconstructing this proof can make it easier to understand the cases that Lean cannot automatically recognize.

Why does {anchorName arrayMapHelperTermIssue}`arrayMapHelper` terminate?
Each iteration checks whether the index {anchorName arrayMapHelperTermIssue}`i` is still in bounds for the array {anchorName arrayMapHelperTermIssue}`arr`.
If so, {anchorName arrayMapHelperTermIssue}`i` is incremented and the loop repeats.
If not, the program terminates.
Because {anchorTerm arrayMapHelperTermIssue}`arr.size` is a finite number, {anchorName arrayMapHelperTermIssue}`i` can be incremented only a finite number of times.
Even though no argument to the function decreases on each call, {anchorTerm ArrayMapHelperOk}`arr.size - i` decreases toward zero.

The value that decreases at each recursive call is called a _measure_.
Lean can be instructed to use a specific expression as the measure of termination by providing a {kw}`termination_by` clause at the end of a definition.
For {anchorName ArrayMapHelperOk}`arrayMapHelper`, the explicit measure looks like this:

```anchor ArrayMapHelperOk
def arrayMapHelper (f : α → β) (arr : Array α)
    (soFar : Array β) (i : Nat) : Array β :=
  if inBounds : i < arr.size then
    arrayMapHelper f arr (soFar.push (f arr[i])) (i + 1)
  else soFar
termination_by arr.size - i
```

同様の停止証明を使って、ある真偽値関数を満たす配列の最初の要素を見つけ、その要素をインデックスの両方を返す関数 {anchorName ArrayFind}`Array.find` を書くことができます：

```anchor ArrayFind
def Array.find (arr : Array α) (p : α → Bool) :
    Option (Nat × α) :=
  findHelper arr p 0
```
ここでもまた、{lit}`i` が増加すると {lit}`arr.size - i` が減少するのでここでも補助関数は終了します：

```anchor ArrayFindHelper
def findHelper (arr : Array α) (p : α → Bool)
    (i : Nat) : Option (Nat × α) :=
  if h : i < arr.size then
    let x := arr[i]
    if p x then
      some (i, x)
    else findHelper arr p (i + 1)
  else none
```

Adding a question mark to {kw}`termination_by` (that is, using {kw}`termination_by?`) causes Lean to explicitly suggest the measure that it chose.
Clicking {lit}`[apply]` replaces {kw}`termination_by?` with the suggested measure:
```anchor ArrayFindHelperSugg
def findHelper (arr : Array α) (p : α → Bool)
    (i : Nat) : Option (Nat × α) :=
  if h : i < arr.size then
    let x := arr[i]
    if p x then
      some (i, x)
    else findHelper arr p (i + 1)
  else none
termination_by?
```
```anchorInfo ArrayFindHelperSugg
Try this:
  [apply] termination_by arr.size - i
```

Not all termination arguments are as quite as simple as this one.
However, the basic structure of identifying some expression based on the function's arguments that will decrease in each call occurs in all termination proofs.
Sometimes, creativity can be required in order to figure out just why a function terminates, and sometimes Lean requires additional proofs in order to accept that the measure in fact decreases.



# 演習問題
%%%
tag := "array-termination-exercises"
%%%

 * Implement a {anchorTerm ForMArr}`ForM m (Array α)` instance on arrays using a tail-recursive accumulator-passing function and a {kw}`termination_by` clause.
 * Reimplement {anchorName ArrayMap}`Array.map`, {anchorName ArrayFind}`Array.find`, and the {anchorName ForMArr}`ForM` instance using {kw}`for`{lit}` ... `{kw}`in`{lit}` ...` loops in the identity monad and compare the resulting code.
 * Reimplement array reversal using a {kw}`for`{lit}` ... `{kw}`in`{lit}` ...` loop in the identity monad. Compare it to the tail-recursive function.
