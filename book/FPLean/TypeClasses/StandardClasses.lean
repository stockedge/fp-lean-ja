module
public import VersoManual
import FPLean.Examples



open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Classes"

set_option pp.rawOnError true

#doc (Manual) "標準クラス" =>
%%%
tag := "standard-classes"
file := "Standard-Classes"
%%%


この節では、Leanの型クラスを使ってオーバーロードできるさまざまな演算子や関数を紹介します。各演算子や関数は型クラスのメソッドに対応します。C++とは異なり、Leanの中置演算子は名前のある関数の省略形として定義されています：これの意味するところは、新しい型に対する演算子のオーバーロードは演算子そのものによる処理ではなく、その裏側にある名前（例えば {moduleName}`HAdd.hAdd` ）を使って行っているということです。

# 算術演算
%%%
tag := "arithmetic-classes"
%%%

ほとんどの算術演算子は異なる型上の演算子として利用可能で、引数の型が異なる場合があり、また出力パラメータがその演算結果の型を決定します。各異なる型上の演算子それぞれに、型クラスとメソッドから {lit}`h` を取り除いた同じ型上の演算子が存在します。例えば {moduleName}`HAdd.hAdd` に対応するものとして、{moduleName}`Add.add` が定義されています。以下の算術演算子がオーバーロードされています：

:::table +header

*
 -  式
 -  脱糖
 -  型クラス名
*
 -  {anchorTerm plusDesugar}`x + y`
 -  {anchorTerm plusDesugar}`HAdd.hAdd x y`
 -  {moduleName}`HAdd`
*
 -  {anchorTerm minusDesugar}`x - y`
 -  {anchorTerm minusDesugar}`HSub.hSub x y`
 -  {moduleName}`HSub`
*
 -  {anchorTerm timesDesugar}`x * y`
 -  {anchorTerm timesDesugar}`HMul.hMul x y`
 -  {moduleName}`HMul`
*
 -  {anchorTerm divDesugar}`x / y`
 -  {anchorTerm divDesugar}`HDiv.hDiv x y`
 -  {moduleName}`HDiv`
*
 -  {anchorTerm modDesugar}`x % y`
 -  {anchorTerm modDesugar}`HMod.hMod x y`
 -  {moduleName}`HMod`
*
 -  {anchorTerm powDesugar}`x ^ y`
 -  {anchorTerm powDesugar}`HPow.hPow x y`
 -  {moduleName}`HPow`
*
 -  {anchorTerm negDesugar}`- x`
 -  {anchorTerm negDesugar}`Neg.neg x`
 -  {moduleName}`Neg`


:::

# ビット演算子
%%%
tag := "bitwise-classes"
%%%

Lean には型クラスを使用してオーバーロードされる標準のビット演算子がたくさんあります。例えば固定幅の型に対するインスタンスとして、{anchorTerm UInt8}`UInt8` や {anchorTerm UInt16}`UInt16` 、{anchorTerm UInt32}`UInt32` 、{anchorTerm UInt64}`UInt64` 、{anchorTerm USize}`USize` などがあります。最後のものは実行環境の1文字に対応するサイズで、通常は32ビットか64ビットです。以下のビット演算子がオーバーロードされています：

:::table +header
*
 -  式
 -  脱糖
 -  型クラス名

*
 -  {anchorTerm bAndDesugar}`x &&& y`
 -  {anchorTerm bAndDesugar}`HAnd.hAnd x y`
 -  {moduleName}`HAnd`
*
 -  {anchorTerm bOrDesugar}`x ||| y`
 -  {anchorTerm bOrDesugar}`HOr.hOr x y`
 -  {moduleName}`HOr`
*
 -  {anchorTerm bXorDesugar}`x ^^^ y`
 -  {anchorTerm bXorDesugar}`HXor.hXor x y`
 -  {moduleName}`HXor`
*
 -  {anchorTerm complementDesugar}`~~~x`
 -  {anchorTerm complementDesugar}`Complement.complement x`
 -  {moduleName}`Complement`
*
 -  {anchorTerm shrDesugar}`x >>> y`
 -  {anchorTerm shrDesugar}`HShiftRight.hShiftRight x y`
 -  {moduleName}`HShiftRight`
*
 -  {anchorTerm shlDesugar}`x <<< y`
 -  {anchorTerm shlDesugar}`HShiftLeft.hShiftLeft x y`
 -  {moduleName}`HShiftLeft`

:::

同じ型上の演算子について、{anchorName chapterIntro}`And` と {anchorName chapterIntro}`Or` という名前は論理結合子としてもうすでに取られてしまっています。そのため、同じ型上の演算子バージョンの {anchorName chapterIntro}`HAnd` と {anchorName chapterIntro}`HOr` は、{anchorName chapterIntro}`And` と {anchorName chapterIntro}`Or` ではなくそれぞれ {anchorName moreOps}`AndOp` と {anchorName moreOps}`OrOp` と名付けられています。

# 同値と順序
%%%
tag := "equality-and-ordering"
%%%

2つの値の同値性を評価するには、通常 {moduleName}`BEq` クラスを使用します。これは「Boolan equality」の省略形です。Leanは定理証明器として使用されるため、Leanには2種類の同値演算子が存在します：
 * {deftech}_真偽値の同値_（Boolean equality）は他のプログラミング言語にも存在する等号と同じです。これは2つの値を取り、{anchorName CoeBoolProp}`Bool` 値を返す関数です。Python やC#と同じように、真偽値の同値は等号を2つ用いて書かれます。Lean は純粋な関数型言語であるため、参照の同値と値の同値という個別の概念はありません。ポインタの中身は直接見ることができません。
 * {deftech}_命題の同値_（Propositional equality）は2つのものが等しいということの数学的な文です。命題の同値は関数ではありません；むしろ証明可能な数学的な文です。これは等号を1つ使って記述されます。命題の同値の文は、この等式の根拠を分類する型のようなものです。

これらの等号の概念はどちらも重要であり、それぞれ異なる目的で用いられます。ある判断が2つの値が等しいかどうかということから構成される必要がある場合、そのプログラムでは真偽値の同値が有効です。例えば、{anchorTerm boolEqTrue}`"Octopus" ==  "Cuttlefish"` は {anchorTerm boolEqTrue}`false` と評価され、{anchorTerm boolEqFalse}`"Octopodes" ==  "Octo".append "podes"` は {anchorTerm boolEqFalse}`true` と評価されます。一方で関数のようないくつかの値については等しいかどうかのチェックができません。例えば {anchorTerm functionEq}`(fun (x : Nat) => 1 + x) == (Nat.succ ·)` は以下のエラーを出力します：
```anchorError functionEq
failed to synthesize instance of type class
  BEq (Nat → Nat)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
このメッセージが示している通り、{lit}`==` は型クラスによるオーバーロードされた演算子です。そのため、式 {anchorTerm beqDesugar}`x == y` は実際には {anchorTerm beqDesugar}`BEq.beq x y` の省略形です。

命題の同値はプログラムの呼び出しではなく、数学的な文です。命題はある文の根拠を記述する型のようなものであるため、真偽値の同値よりも {anchorName readFile}`String` や {anchorTerm moreOps}`Nat → List Int` などのような型との共通点が多いです。このため、この同値は自動的にチェックすることができません。しかし、2つの式の同値性は、その2つが同じ型である限り Lean で記述することはできます。したがって {anchorTerm functionEqProp}`(fun (x : Nat) => 1 + x) = (Nat.succ ·)` は文として完全に妥当に成立しています。数学の観点において、2つの関数が同値であるとは同じ入力から同じ出力に写す場合のことであるため、先ほどの文は真となります。にもかかわらずこの事実を Lean に納得させるためには1行の証明が必要になります。

一般的に、Leanを定理証明器ではなくプログラミング言語として用いる場合には命題よりも真偽値の関数に頼るほうが非常に容易です。しかし、{moduleName}`Bool` のコンストラクタに {moduleName}`true` と {moduleName}`false` という名前が付けられているため、この違いは時として曖昧です。またいくつかの命題はブール関数と同じようにチェックすることができ、これを_決定可能_（decidable）と呼びます。命題が真か偽かをチェックする関数は_決定手続き_（decision procedure）と呼ばれ、命題の真偽の_根拠_を返します。決定可能な命題の例としては、自然数か文字列の等式と不等式、そしてそれ自体が決定可能な命題同士を「かつ」と「または」で組み合わせたものなどがあります。

:::paragraph
Leanでは、{kw}`if` は決定可能な命題と組み合わせることができます。例えば、{anchorTerm twoLessFour}`2 < 4` は以下のように命題になります：
```anchor twoLessFour
#check 2 < 4
```
```anchorInfo twoLessFour
2 < 4 : Prop
```
このように命題であるにもかかわらず、{kw}`if` の条件として用いても全く問題ありません。例えば、{anchorTerm ifProp}`if 2 < 4 then 1 else 2` は {moduleName}`Nat` 型を持ち、{anchorTerm ifProp}`1` と評価されます。
:::

すべての命題が決定可能ではありません。仮にそうだとすると、コンピュータは決定手続きを実行するだけでどんな真である命題でも証明できることとなり、数学者は失業してしまうでしょう。より具体的に言うと、決定可能な命題は決定手続きを含む {anchorName DecLTLEPos}`Decidable` 型クラスのインスタンスを持っています。決定可能でない命題を {anchorName CoeBoolProp}`Bool` のように使おうとすると、{anchorName DecLTLEPos}`Decidable` のインスタンスの検索に失敗してしまいます。例えば、{anchorTerm funEqDec}`if (fun (x : Nat) => 1 + x) = (Nat.succ ·) then "yes" else "no"` の結果は次のようになります：
```anchorError funEqDec
failed to synthesize instance of type class
  Decidable ((fun x => 1 + x) = fun x => x.succ)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

以下の命題（通常は決定可能である）はそれぞれ下記の型クラスでオーバーロードされています：

:::table +header
*
 -  式
 -  脱糖
 -  型クラス名
*
 -  {anchorTerm ltDesugar}`x < y`
 -  {anchorTerm ltDesugar}`LT.lt x y`
 -  {moduleName}`LT`
*
 -  {anchorTerm leDesugar}`x ≤ y`
 -  {anchorTerm leDesugar}`LE.le x y`
 -  {moduleName}`LE`
*
 -  {anchorTerm gtDesugar}`x > y`
 -  {anchorTerm gtDesugar}`LT.lt y x`
 -  {moduleName}`LT`
*
 -  {anchorTerm geDesugar}`x ≥ y`
 -  {anchorTerm geDesugar}`LE.le y x`
 -  {moduleName}`LE`
:::

新しい命題の定義の仕方についてはまだ披露していないため、{moduleName}`LT` と {moduleName}`LE` のまったく新しいインスタンスを定義するのは難しいかもしれません。しかし、既存のインスタンスを使って定義できます。{anchorName LTPos}`Pos` の {moduleName}`LT` と {moduleName}`LE` のインスタンスでは、{moduleName}`Nat` の既存のインスタンスを使えます：

```anchor LTPos
instance : LT Pos where
  lt x y := LT.lt x.toNat y.toNat
```

```anchor LEPos
instance : LE Pos where
  le x y := LE.le x.toNat y.toNat
```
これらの命題はデフォルトでは決定可能ではありません。Lean がインスタンスを合成する際、命題の定義を展開しないためです。このギャップは {anchorName DecLTLEPos}`inferInstance` 演算子で補えます。この演算子は、インスタンスが存在すればそれを見つけ出します。型注釈を指定すると、{anchorName DecLTLEPos}`inferInstance` は展開されたバージョンである {anchorTerm DecLTLEPos}`Decidable (x.toNat < y.toNat)` と {anchorTerm DecLTLEPos}`Decidable (x.toNat ≤ y.toNat)` のインスタンスを推論します：

```anchor DecLTLEPos
instance {x : Pos} {y : Pos} : Decidable (x < y) :=
  (inferInstance : Decidable (x.toNat < y.toNat))

instance {x : Pos} {y : Pos} : Decidable (x ≤ y) :=
  (inferInstance : Decidable (x.toNat ≤ y.toNat))
```
型チェッカは、命題の定義が一致していることを確認します。これらを取り違えるとエラーになります：
```anchor LTLEMismatch
instance {x : Pos} {y : Pos} : Decidable (x ≤ y) :=
  (inferInstance : Decidable (x.toNat < y.toNat))
```
```anchorError LTLEMismatch
Type mismatch
  inferInstance
has type
  Decidable (x.toNat < y.toNat)
but is expected to have type
  Decidable (x ≤ y)
```

:::paragraph
{lit}`<` と {lit}`==`、{lit}`>` を使った値の比較は効率的ではありません。ある値が別の値未満かどうかをチェックし、次にそれらが等しいかどうかのチェックをするとなると、同じデータ全体を2回走査する必要があり、大きなデータ構造では時間がかかってしまいます。この問題を解決するために、JavaとC#には標準でそれぞれ {java}`compareTo` と {CSharp}`CompareTo` メソッドがあり、これをクラスでオーバーライドすることで、3つの操作を同時に実装することができます。これらのメソッドは、受け取るオブジェクトが引数未満の場合は負の整数を返し、等しい場合は0を返し、引数より大きい場合は正の整数を返します。Lean ではこのように整数を使った手法のオーバーロードではなく、これら3つのケースを記述する組み込みの帰納型を持っています：
```anchor Ordering
inductive Ordering where
  | lt
  | eq
  | gt
```
{anchorName OrdPos}`Ord` 型クラスをオーバーロードすることでこれらの比較を実現できます。{anchorName OrdPos}`Pos` に対して、インスタンスの実装は以下のように書けます：
```anchor OrdPos
def Pos.comp : Pos → Pos → Ordering
  | Pos.one, Pos.one => Ordering.eq
  | Pos.one, Pos.succ _ => Ordering.lt
  | Pos.succ _, Pos.one => Ordering.gt
  | Pos.succ n, Pos.succ k => comp n k

instance : Ord Pos where
  compare := Pos.comp
```
Leanにおいて、Javaでの {java}`compareTo` のアプローチが有効であるようなシチュエーションでは、{moduleName}`Ord.compare` を使いましょう。
:::

# ハッシュ化
%%%
tag := "hashing"
%%%

JavaとC#ではそれぞれ {java}`hashCode` と {CSharp}`GetHashCode` メソッドを有しており、ハッシュテーブルのようなデータ構造で使用する値のハッシュを計算します。Lean において {anchorName Hashable}`Hashable` 型クラスがこれに相当します：

```anchor Hashable
class Hashable (α : Type) where
  hash : α → UInt64
```
もし2つの値がその型の {moduleName}`BEq` インスタンスのもとで等しいとみなされるなら、それらは同じハッシュを持つべきです。言い換えると、もし {anchorTerm HashableSpec}`x == y` ならば、{anchorTerm HashableSpec}`hash x == hash y` となります。もし {anchorTerm HashableSpec}`x ≠ y` ならば、{anchorTerm HashableSpec}`hash x` と {anchorTerm HashableSpec}`hash y` は必ずしも異なるとは限りません（というのも、{moduleName}`UInt64` に属する値の数よりも {moduleName}`Nat` の方が無限に多いためです）が、ハッシュで構築されたデータ構造は等しくない値が等しくないハッシュを持つ可能性が高い方がパフォーマンスが向上します。このような期待はJavaやC#でも同様です。

標準ライブラリには {anchorTerm mixHash}`UInt64 → UInt64 → UInt64` 型の関数 {anchorTerm mixHash}`mixHash` があり、コンストラクタの異なるフィールドのハッシュを結合するために使用できます。各コンストラクタに一意な番号を割り当て、その番号と各フィールドのハッシュを融合することで、帰納的なデータ型のための合理的なハッシュ関数を書くことができます。例えば、{anchorName HashablePos}`Pos` に対する {anchorName HashablePos}`Hashable` インスタンスは次のように書けます：

```anchor HashablePos
def hashPos : Pos → UInt64
  | Pos.one => 0
  | Pos.succ n => mixHash 1 (hashPos n)

instance : Hashable Pos where
  hash := hashPos
```

:::paragraph
多相型に対する {anchorTerm HashableNonEmptyList}`Hashable` インスタンスは再帰的なインスタンス検索が可能です。{anchorTerm HashableNonEmptyList}`NonEmptyList α` のハッシュ化は {anchorName HashableNonEmptyList}`α` がハッシュ化できる場合にのみ可能です：
```anchor HashableNonEmptyList
instance [Hashable α] : Hashable (NonEmptyList α) where
  hash xs := mixHash (hash xs.head) (hash xs.tail)
```
:::
:::paragraph
二分木は再帰と {anchorName TreeHash}`BEq` と {anchorName TreeHash}`Hashable` の実装に対するインスタンスの再帰的な検索の両方を利用します：

```anchor TreeHash
inductive BinTree (α : Type) where
  | leaf : BinTree α
  | branch : BinTree α → α → BinTree α → BinTree α

def eqBinTree [BEq α] : BinTree α → BinTree α → Bool
  | BinTree.leaf, BinTree.leaf =>
    true
  | BinTree.branch l x r, BinTree.branch l2 x2 r2 =>
    x == x2 && eqBinTree l l2 && eqBinTree r r2
  | _, _ =>
    false

instance [BEq α] : BEq (BinTree α) where
  beq := eqBinTree

def hashBinTree [Hashable α] : BinTree α → UInt64
  | BinTree.leaf =>
    0
  | BinTree.branch left x right =>
    mixHash 1
      (mixHash (hashBinTree left)
        (mixHash (hash x)
          (hashBinTree right)))

instance [Hashable α] : Hashable (BinTree α) where
  hash := hashBinTree
```
:::

# 標準の型クラスの自動的な導出
%%%
tag := "deriving-standard-classes"
%%%

{moduleName}`BEq` や {moduleName}`Hashable` のようなクラスのインスタンスを手作業で実装するのは非常に面倒です。Lean には_インスタンス導出_（instance deriving）と呼ばれる機能があります。この機能により、コンパイラが自動的に多くの型クラスに対して行儀のよい（well-behaved）インスタンスを構築することができます。実は、{ref "polymorphism"}[多相性に関する最初の節] の {anchorName Firewood (module:=Examples.Intro)}`Firewood` の定義にある {anchorTerm Firewood (module := Examples.Intro)}`deriving Repr` というフレーズはインスタンス導出の一例です。

インスタンスは2つの方法で導出することができます。1つ目は構造体や帰納型を定義する時です。この場合、型宣言の最後に {kw}`deriving` を追加し、その後にインスタンスを導出させるクラスの名前を追加します。すでに定義されている型の場合は、単独の {kw}`deriving` コマンドを使用することができます。{kw}`deriving instance`{lit}` C1, C2, ... `{kw}`for`{lit}` T` と書くことで、{lit}`T` 型に対して {lit}`C1, C2, ...` のインスタンスを後から導出させることができます。

{anchorName BEqHashableDerive}`Pos` と {anchorName BEqHashableDerive}`NonEmptyList` に対しての {moduleName}`BEq` と {moduleName}`Hashable` のインスタンスは非常に少ないコード量で導出することができます：

```anchor BEqHashableDerive
deriving instance BEq, Hashable for Pos
deriving instance BEq, Hashable for NonEmptyList
```

このほか、例えば以下のクラスに対してもインスタンスの導出が可能です：

 * {moduleName}`Inhabited`
 * {moduleName}`BEq`
 * {moduleName}`Repr`
 * {moduleName}`Hashable`
 * {moduleName}`Ord`

しかし場合によっては、{moduleName}`Ord` インスタンスの導出がアプリケーションで必要とされる順序とならないことがあります。このような場合では、手作業で {moduleName}`Ord` インスタンスを書いても問題はありません。インスタンスを導出させることができるクラスのコレクションの拡張はLeanに精通したユーザでないと難しいでしょう。

プログラマの生産性とコードの可読性という明確な利点のほかに、インスタンスの導出はコードの保守を容易にします。なぜなら導出されたインスタンスは型の定義に付随して更新されるからです。コードの変更をレビューする際、データ型の更新を伴う修正ははるかに読みやすくなります。同値テストやハッシュ計算について各行ごとに形式的な修正をいちいちする必要がないからです。

# 結合
%%%
tag := "append-class"
%%%

多くのデータ型には、ある種のデータの結合のための演算子があります。Leanにおいて2つの値の結合は {anchorName HAppend}`HAppend` という型クラスでオーバーロードされます。これは算術演算に使われるような異なる型上の演算です：

```anchor HAppend
class HAppend (α : Type) (β : Type) (γ : outParam Type) where
  hAppend : α → β → γ
```
構文 {anchorTerm desugarHAppend}`xs ++ ys` は {anchorTerm desugarHAppend}`HAppend.hAppend xs ys` と脱糖されます。同じ型上のケースにおいては、下記のような通常のパターンに従った {moduleName}`Append` のインスタンスを実装するだけで充分です：

```anchor AppendNEList
instance : Append (NonEmptyList α) where
  append xs ys :=
    { head := xs.head, tail := xs.tail ++ ys.head :: ys.tail }
```

上記のインスタンスを定義することで：
```anchor appendSpiders
#eval idahoSpiders ++ idahoSpiders
```
は以下の出力になります：
```anchorInfo appendSpiders
{ head := "Banded Garden Spider",
  tail := ["Long-legged Sac Spider",
           "Wolf Spider",
           "Hobo Spider",
           "Cat-faced Spider",
           "Banded Garden Spider",
           "Long-legged Sac Spider",
           "Wolf Spider",
           "Hobo Spider",
           "Cat-faced Spider"] }
```

同様に、{moduleName}`HAppend` の定義によって、空でないリストを普通にリストに追加することができます：

```anchor AppendNEListList
instance : HAppend (NonEmptyList α) (List α) (NonEmptyList α) where
  hAppend xs ys :=
    { head := xs.head, tail := xs.tail ++ ys }
```
このインスタンスによって以下が可能になり、
```anchor appendSpidersList
#eval idahoSpiders ++ ["Trapdoor Spider"]
```
以下の出力になります。
```anchorInfo appendSpidersList
{ head := "Banded Garden Spider",
  tail := ["Long-legged Sac Spider", "Wolf Spider", "Hobo Spider", "Cat-faced Spider", "Trapdoor Spider"] }
```

# 関手
%%%
tag := "Functor"
%%%

多相型 {deftech}_関手_（functor）とは、その型に格納されているすべての要素を何かしらの関数で変換する {anchorName FunctorDef}`map` という名前の関数のオーバーロードを持ちます。ほとんどの言語でこの用語が使われており、例えばC#では {CSharp}`System.Linq.Enumerable.Select` と呼ばれるものがこの {anchorName FunctorDef}`map` に相当します。例えば、関数をリスト全体にマッピングすると、入力のリストの各要素がその関数の結果で置き換えられた新しいリストが作成されます。関数 {anchorName optionFMeta}`f` を {anchorName optionFMeta}`Option` にマッピングすると、{anchorName optionFMeta}`none` はそのままにし、{anchorTerm optionFMeta}`some x` を {anchorTerm optionFMeta}`some (f x)` に置き換えます。

以下が関手の例と、{anchorName FunctorDef}`Functor` インスタンスが {anchorName FunctorDef}`map` をどのようにオーバーロードしているかの例です：
 * {anchorTerm mapList}`Functor.map (· + 5) [1, 2, 3]` は {anchorTerm mapList}`[6, 7, 8]` と評価されます。
 * {anchorTerm mapOption}`Functor.map toString (some (List.cons 5 List.nil))` は {anchorTerm mapOption}`some "[5]"` と評価されます。
 * {anchorTerm mapListList}`Functor.map List.reverse [[1, 2, 3], [4, 5, 6]]` は {anchorTerm mapListList}`[[3, 2, 1], [6, 5, 4]]` と評価されます。

このような一般的な演算に対して {anchorName mapList}`Functor.map` という名前は少々長いため、Leanは関数をマッピングするための中置演算子を提供しており、 {lit}`<$>` と書かれます。これにより先ほどの例は次のように書き換えることができます：
 * {anchorTerm mapInfixList}`(· + 5) <$> [1, 2, 3]` は {anchorTerm mapInfixList}`[6, 7, 8]` と評価されます。
 * {anchorTerm mapInfixOption}`toString <$> (some (List.cons 5 List.nil))` は {anchorTerm mapInfixOption}`some "[5]"` と評価されます。
 * {anchorTerm mapInfixListList}`List.reverse <$> [[1, 2, 3], [4, 5, 6]]` は {anchorTerm mapInfixListList}`[[3, 2, 1], [6, 5, 4]]` と評価されます。

{anchorTerm FunctorNonEmptyList}`NonEmptyList` に対する {anchorTerm FunctorNonEmptyList}`Functor` のインスタンスは {anchorName FunctorNonEmptyList}`map` 関数の設定を必要とします。

```anchor FunctorNonEmptyList
instance : Functor NonEmptyList where
  map f xs := { head := f xs.head, tail := f <$> xs.tail }
```
ここで、後続のリストに対しては {moduleName}`List` に対する {anchorTerm FunctorNonEmptyList}`Functor` インスタンスの {anchorTerm FunctorNonEmptyList}`map` を使用してマッピングしています。このインスタンスは {anchorTerm FunctorNonEmptyListA}`NonEmptyList α` ではなく {anchorTerm FunctorNonEmptyList}`NonEmptyList` に対して定義されています。というのも、引数の型として {anchorTerm FunctorNonEmptyListA}`α` はこの型クラスの構成に何の関与もないからです。{anchorTerm FunctorNonEmptyList}`NonEmptyList` は要素の型が何であろうと、関数をマッピングすることができます。もし {anchorTerm FunctorNonEmptyListA}`α` がクラスのパラメータであれば、{anchorTerm FunctorNonEmptyListA}`NonEmptyList Nat` に対してのみ動作する {anchorTerm FunctorNonEmptyList}`Functor` のバージョンを作ることは可能ですが、{anchorName FunctorNonEmptyList}`map` がどのような要素の型に対しても動作するという性質は関手であることの一部になっています。

:::paragraph
以下が {anchorTerm FunctorPPoint}`PPoint` に対する {anchorTerm FunctorPPoint}`Functor` のインスタンスです：

```anchor FunctorPPoint
instance : Functor PPoint where
  map f p := { x := f p.x, y := f p.y }
```
このケースにおいて、{anchorName FunctorPPoint}`f` は {anchorName FunctorPPoint}`x` と {anchorName FunctorPPoint}`y` の両方に適用されます。
:::

関手に含まれる型自体が関手である場合でも、関数のマッピングは1つ下の階層にしか行きません。つまり、{anchorTerm NEPP}`NonEmptyList (PPoint Nat)` に対して {anchorName FunctorPPoint}`map` を使用する場合、マッピングされる関数は {moduleName}`Nat` ではなく {anchorTerm NEPP}`PPoint Nat` を引数に取る必要があります。

{anchorName FunctorLaws}`Functor` クラスの定義では、まだ紹介していないもう一つの言語機能である、デフォルトのメソッド定義を使用しています。通常、クラスは相互に関連するようなオーバーロード可能な演算の最小セットを指定し、より大きな機能のライブラリを提供するために、インスタンスの暗黙引数を持つ多相関数を使用します。例えば、関数 {anchorName concat}`concat` は要素が追加可能な空でないリストを連結することができます：

```anchor concat
def concat [Append α] (xs : NonEmptyList α) : α :=
  let rec catList (start : α) : List α → α
    | [] => start
    | (z :: zs) => catList (start ++ z) zs
  catList xs.head xs.tail
```
しかし、クラスによってはデータ型の内部を知っていた方が効率的に実装できるような演算も存在します。

このような場合、デフォルトのメソッド定義を提供することができます。デフォルトのメソッド定義は、ほかのメソッドから見たメソッドのデフォルトの実装を提供します。しかし、インスタンスを実装する際には、このデフォルト実装より効率的なものがあれば、それを用いてオーバーライドすることもできます。デフォルトのメソッド定義は {kw}`class` 定義の中で {lit}`:=` を用いて行われます。

{anchorName FunctorDef}`Functor` の場合、マッピングされる関数が引数を無視する時、より効率的な {anchorName FunctorDef}`map` の実装方法を持つ型があります。引数を無視する関数は常に同じ値を返すので、_定数関数_（constant function）と呼ばれます。以下は {anchorName FunctorDef}`mapConst` がデフォルトで実装されている {anchorName FunctorDef}`Functor` の定義です：

```anchor FunctorDef
class Functor (f : Type → Type) where
  map : {α β : Type} → (α → β) → f α → f β

  mapConst {α β : Type} (x : α) (coll : f β) : f α :=
    map (fun _ => x) coll
```

{moduleName}`BEq` を考慮しない {anchorName HashableSpec}`Hashable` インスタンスがバグをはらむように、関数をマッピングする際にデータを移動する {moduleName}`Functor` インスタンスもバグを生みます。例えば、{moduleName}`List` に対するバグを含む {moduleName}`Functor` インスタンスは、引数を捨てて常にリストを返したり、リストを反転させたりするものなどです。また、{moduleName}`PPoint` のまずい {moduleName}`Functor` インスタンスは {anchorName FunctorPPointBad}`x` と {anchorName FunctorPPointBad}`y` の両方のフィールドに {anchorTerm FunctorPPointBad}`f x` を置いたり、それらを入れ替えたりするものもあるでしょう。具体的には、{anchorName FunctorDef}`Functor` インスタンスは次の2つのルールに従う必要があります：
 1. 恒等関数のマッピングはもともとの引数をそのまま返さなければならない。
 2. 2つの関数を合成した関数のマッピングはそれぞれをマッピングしたものを合成したものと同じ作用を持たなければならない。

より正式には、最初のルールは {anchorTerm FunctorLaws}`id <$> x` が {anchorTerm FunctorLaws}`x` に等しいことを指します。2番目のルールは {anchorTerm FunctorLaws}`map (fun y => f (g y)) x` が {anchorTerm FunctorLaws}`map f (map g x)` に等しいことを述べています。合成 {anchorTerm compDef}`f ∘ g` は {anchorTerm compDef}`fun y => f (g y)` とも書くことができます。これらのルールは {anchorName FunctorDef}`map` の実装がデータを移動したり、一部を削除したりしてしまうことを防ぎます。

# 見るかもしれないメッセージ
%%%
tag := "standard-classes-messages"
%%%

Leanはすべてのクラスのインスタンスを導出させることはできません。例えば、次のコードは
```anchor derivingNotFound
deriving instance ToString for NonEmptyList
```
以下のエラーを引き起こします：
```anchorError derivingNotFound
No deriving handlers have been implemented for class `ToString`
```
{anchorTerm derivingNotFound}`deriving instance` を呼び出すと、Leanは型クラスのインスタンスに対するコードジェネレータの内部テーブルを参照します。もし対応するコードジェネレータが見つかれば、インスタンスを生成するために指定された型に対してそのコードジェネレータが呼び出されます。しかし、このメッセージは {anchorName derivingNotFound}`ToString` のコードジェネレータが見つからなかったことを意味します。

# 演習問題
%%%
tag := "standard-classes-exercises"
%%%

 * {anchorTerm moreOps}`HAppend (List α) (NonEmptyList α) (NonEmptyList α)` のインスタンスを記述し、動作を確認してください。
 * 二分木のデータ型に対して {anchorTerm FunctorLaws}`Functor` インスタンスを実装してください。
