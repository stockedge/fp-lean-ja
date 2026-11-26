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

Most arithmetic operators are available in a heterogeneous form, where the arguments may have different type and an output parameter decides the type of the resulting expression.
For each heterogeneous operator, there is a corresponding homogeneous version that can be found by removing the letter {lit}`h`, so that {moduleName}`HAdd.hAdd` becomes {moduleName}`Add.add`.
The following arithmetic operators are overloaded:

:::table +header

*
 -  Expression
 -  Desugaring
 -  Class Name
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

Lean contains a number of standard bitwise operators that are overloaded using type classes.
There are instances for fixed-width types such as {anchorTerm UInt8}`UInt8`, {anchorTerm UInt16}`UInt16`, {anchorTerm UInt32}`UInt32`, {anchorTerm UInt64}`UInt64`, and {anchorTerm USize}`USize`.
The latter is the size of words on the current platform, typically 32 or 64 bits.
The following bitwise operators are overloaded:

:::table +header
*
 -  Expression
 -  Desugaring
 -  Class Name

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

Because the names {anchorName chapterIntro}`And` and {anchorName chapterIntro}`Or` are already taken as the names of logical connectives, the homogeneous versions of {anchorName chapterIntro}`HAnd` and {anchorName chapterIntro}`HOr` are called {anchorName moreOps}`AndOp` and {anchorName moreOps}`OrOp` rather than {anchorName chapterIntro}`And` and {anchorName chapterIntro}`Or`.

# 同値と順序
%%%
tag := "equality-and-ordering"
%%%

2つの値の同値性を評価するには、通常 {moduleName}`BEq` クラスを使用します。これは「Boolan equality」の省略形です。Leanは定理証明器として使用されるため、Leanには2種類の同値演算子が存在します：
 * {deftech}_Boolean equality_ is the same kind of equality that is found in other programming languages. It is a function that takes two values and returns a {anchorName CoeBoolProp}`Bool`. Boolean equality is written with two equals signs, just as in Python and C#. Because Lean is a pure functional language, there's no separate notions of reference vs value equality—pointers cannot be observed directly.
 * {deftech}_Propositional equality_ is the mathematical statement that two things are equal. Propositional equality is not a function; rather, it is a mathematical statement that admits proof. It is written with a single equals sign. A statement of propositional equality is like a type that classifies evidence of this equality.

Both notions of equality are important, and used for different purposes.
Boolean equality is useful in programs, when a decision needs to be made about whether two values are equal.
For example, {anchorTerm boolEqTrue}`"Octopus" ==  "Cuttlefish"` evaluates to {anchorTerm boolEqTrue}`false`, and {anchorTerm boolEqFalse}`"Octopodes" ==  "Octo".append "podes"` evaluates to {anchorTerm boolEqFalse}`true`.
Some values, such as functions, cannot be checked for equality.
For example, {anchorTerm functionEq}`(fun (x : Nat) => 1 + x) == (Nat.succ ·)` yields the error:
```anchorError functionEq
failed to synthesize instance of type class
  BEq (Nat → Nat)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
As this message indicates, {lit}`==` is overloaded using a type class.
The expression {anchorTerm beqDesugar}`x == y` is actually shorthand for {anchorTerm beqDesugar}`BEq.beq x y`.

Propositional equality is a mathematical statement rather than an invocation of a program.
Because propositions are like types that describe evidence for some statement, propositional equality has more in common with types like {anchorName readFile}`String` and {anchorTerm moreOps}`Nat → List Int` than it does with Boolean equality.
This means that it can't automatically be checked.
However, the equality of any two expressions can be stated in Lean, so long as they have the same type.
The statement {anchorTerm functionEqProp}`(fun (x : Nat) => 1 + x) = (Nat.succ ·)` is a perfectly reasonable statement.
From the perspective of mathematics, two functions are equal if they map equal inputs to equal outputs, so this statement is even true, though it requires a one-line proof to convince Lean of this fact.

一般的に、Leanを定理証明器ではなくプログラミング言語として用いる場合には命題よりも真偽値の関数に頼るほうが非常に容易です。しかし、{moduleName}`Bool` のコンストラクタに {moduleName}`true` と {moduleName}`false` という名前が付けられているため、この違いは時として曖昧です。またいくつかの命題はブール関数と同じようにチェックすることができ、これを_決定可能_（decidable）と呼びます。命題が真か偽かをチェックする関数は_決定手続き_（decision procedure）と呼ばれ、命題の真偽の_根拠_を返します。決定可能な命題の例としては、自然数か文字列の等式と不等式、そしてそれ自体が決定可能な命題同士を「かつ」と「または」で組み合わせたものなどがあります。

:::paragraph
Leanでは、{kw}`if` は決定可能な命題と組み合わせることができます。例えば、{anchorTerm twoLessFour}`2 < 4` は以下のように命題になります：
```anchor twoLessFour
#check 2 < 4
```
```anchorInfo twoLessFour
2 < 4 : Prop
```
Nonetheless, it is perfectly acceptable to write it as the condition in an {kw}`if`.
For example, {anchorTerm ifProp}`if 2 < 4 then 1 else 2` has type {moduleName}`Nat` and evaluates to {anchorTerm ifProp}`1`.
:::

Not all propositions are decidable.
If they were, then computers would be able to prove any true proposition just by running the decision procedure, and mathematicians would be out of a job.
More specifically, decidable propositions have an instance of the {anchorName DecLTLEPos}`Decidable` type class, which contains the decision procedure.
Trying to use a proposition that isn't decidable as if it were a {anchorName CoeBoolProp}`Bool` results in a failure to find the {anchorName DecLTLEPos}`Decidable` instance.
For example, {anchorTerm funEqDec}`if (fun (x : Nat) => 1 + x) = (Nat.succ ·) then "yes" else "no"` results in:
```anchorError funEqDec
failed to synthesize instance of type class
  Decidable ((fun x => 1 + x) = fun x => x.succ)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

以下の命題（通常は決定可能である）はそれぞれ下記の型クラスでオーバーロードされています：

:::table +header
*
 -  Expression
 -  Desugaring
 -  Class Name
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

Because defining new propositions hasn't yet been demonstrated, it may be difficult to define completely new instances of {moduleName}`LT` and {moduleName}`LE`.
However, they can be defined in terms of existing instances.
{moduleName}`LT` and {moduleName}`LE` instances for {anchorName LTPos}`Pos` can use the existing instances for {moduleName}`Nat`:

```anchor LTPos
instance : LT Pos where
  lt x y := LT.lt x.toNat y.toNat
```

```anchor LEPos
instance : LE Pos where
  le x y := LE.le x.toNat y.toNat
```
These propositions are not decidable by default because Lean doesn't unfold the definitions of propositions while synthesizing an instance.
This can be bridged using the {anchorName DecLTLEPos}`inferInstance` operator, which finds an instance if it exists.
The type annotations direct {anchorName DecLTLEPos}`inferInstance` to infer instances of {anchorTerm DecLTLEPos}`Decidable (x.toNat < y.toNat)` and {anchorTerm DecLTLEPos}`Decidable (x.toNat ≤ y.toNat)`, which are the unfolded versions:

```anchor DecLTLEPos
instance {x : Pos} {y : Pos} : Decidable (x < y) :=
  (inferInstance : Decidable (x.toNat < y.toNat))

instance {x : Pos} {y : Pos} : Decidable (x ≤ y) :=
  (inferInstance : Decidable (x.toNat ≤ y.toNat))
```
The type checker confirms that the definitions of the propositions match.
Confusing them results in an error:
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
Comparing values using {lit}`<`, {lit}`==`, and {lit}`>` can be inefficient.
Checking first whether one value is less than another, and then whether they are equal, can require two traversals over large data structures.
To solve this problem, Java and C# have standard {java}`compareTo` and {CSharp}`CompareTo` methods (respectively) that can be overridden by a class in order to implement all three operations at the same time.
These methods return a negative integer if the receiver is less than the argument, zero if they are equal, and a positive integer if the receiver is greater than the argument.
Rather than overloading the meaning of integers, Lean has a built-in inductive type that describes these three possibilities:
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

Java and C# have {java}`hashCode` and {CSharp}`GetHashCode` methods, respectively, that compute a hash of a value for use in data structures such as hash tables.
The Lean equivalent is a type class called {anchorName Hashable}`Hashable`:

```anchor Hashable
class Hashable (α : Type) where
  hash : α → UInt64
```
もし2つの値がその型の {moduleName}`BEq` インスタンスのもとで等しいとみなされるなら、それらは同じハッシュを持つべきです。言い換えると、もし {anchorTerm HashableSpec}`x == y` ならば、{anchorTerm HashableSpec}`hash x == hash y` となります。もし {anchorTerm HashableSpec}`x ≠ y` ならば、{anchorTerm HashableSpec}`hash x` と {anchorTerm HashableSpec}`hash y` は必ずしも異なるとは限りません（というのも、{moduleName}`UInt64` に属する値の数よりも {moduleName}`Nat` の方が無限に多いためです）が、ハッシュで構築されたデータ構造は等しくない値が等しくないハッシュを持つ可能性が高い方がパフォーマンスが向上します。このような期待はJavaやC#でも同様です。

The standard library contains a function {anchorTerm mixHash}`mixHash` with type {anchorTerm mixHash}`UInt64 → UInt64 → UInt64` that can be used to combine hashes for different fields for a constructor.
A reasonable hash function for an inductive datatype can be written by assigning a unique number to each constructor, and then mixing that number with the hashes of each field.
For example, a {anchorName HashablePos}`Hashable` instance for {anchorName HashablePos}`Pos` can be written:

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

Instance of classes like {moduleName}`BEq` and {moduleName}`Hashable` are often quite tedious to implement by hand.
Lean includes a feature called _instance deriving_ that allows the compiler to automatically construct well-behaved instances of many type classes.
In fact, the {anchorTerm Firewood (module := Examples.Intro)}`deriving Repr` phrase in the definition of {anchorName Firewood (module:=Examples.Intro)}`Firewood` in the {ref "polymorphism"}[first section on polymorphism] is an example of instance deriving.

Instances can be derived in two ways.
The first can be used when defining a structure or inductive type.
In this case, add {kw}`deriving` to the end of the type declaration followed by the names of the classes for which instances should be derived.
For a type that is already defined, a standalone {kw}`deriving` command can be used.
Write {kw}`deriving instance`{lit}` C1, C2, ... `{kw}`for`{lit}` T` to derive instances of {lit}`C1, C2, ...` for the type {lit}`T` after the fact.

{anchorName BEqHashableDerive}`Pos` と {anchorName BEqHashableDerive}`NonEmptyList` に対しての {moduleName}`BEq` と {moduleName}`Hashable` のインスタンスは非常に少ないコード量で導出することができます：

```anchor BEqHashableDerive
deriving instance BEq, Hashable for Pos
deriving instance BEq, Hashable for NonEmptyList
```

Instances can be derived for at least the following classes:

 * {moduleName}`Inhabited`
 * {moduleName}`BEq`
 * {moduleName}`Repr`
 * {moduleName}`Hashable`
 * {moduleName}`Ord`

しかし場合によっては、{moduleName}`Ord` インスタンスの導出がアプリケーションで必要とされる順序とならないことがあります。このような場合では、手作業で {moduleName}`Ord` インスタンスを書いても問題はありません。インスタンスを導出させることができるクラスのコレクションの拡張はLeanに精通したユーザでないと難しいでしょう。

Aside from the clear advantages in programmer productivity and code readability, deriving instances also makes code easier to maintain, because the instances are updated as the definitions of types evolve.
When reviewing changes to code, modifications that involve updates to datatypes are much easier to read without line after line of formulaic modifications to equality tests and hash computation.

# 結合
%%%
tag := "append-class"
%%%

多くのデータ型には、ある種のデータの結合のための演算子があります。Leanにおいて2つの値の結合は {anchorName HAppend}`HAppend` という型クラスでオーバーロードされます。これは算術演算に使われるような異なる型上の演算です：

```anchor HAppend
class HAppend (α : Type) (β : Type) (γ : outParam Type) where
  hAppend : α → β → γ
```
The syntax {anchorTerm desugarHAppend}`xs ++ ys` desugars to {anchorTerm desugarHAppend}`HAppend.hAppend xs ys`.
For homogeneous cases, it's enough to implement an instance of {moduleName}`Append`, which follows the usual pattern:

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

A polymorphic type is a {deftech}_functor_ if it has an overload for a function named {anchorName FunctorDef}`map` that transforms every element contained in it by a function.
While most languages use this terminology, C#'s equivalent of {anchorName FunctorDef}`map` is called {CSharp}`System.Linq.Enumerable.Select`.
For example, mapping a function over a list constructs a new list in which each entry from the starting list has been replaced by the result of the function on that entry.
Mapping a function {anchorName optionFMeta}`f` over an {anchorName optionFMeta}`Option` leaves {anchorName optionFMeta}`none` untouched, and replaces {anchorTerm optionFMeta}`some x` with {anchorTerm optionFMeta}`some (f x)`.

以下が関手の例と、{anchorName FunctorDef}`Functor` インスタンスが {anchorName FunctorDef}`map` をどのようにオーバーロードしているかの例です：
 * {anchorTerm mapList}`Functor.map (· + 5) [1, 2, 3]` evaluates to {anchorTerm mapList}`[6, 7, 8]`
 * {anchorTerm mapOption}`Functor.map toString (some (List.cons 5 List.nil))` evaluates to {anchorTerm mapOption}`some "[5]"`
 * {anchorTerm mapListList}`Functor.map List.reverse [[1, 2, 3], [4, 5, 6]]` evaluates to {anchorTerm mapListList}`[[3, 2, 1], [6, 5, 4]]`

このような一般的な演算に対して {anchorName mapList}`Functor.map` という名前は少々長いため、Leanは関数をマッピングするための中置演算子を提供しており、 {lit}`<$>` と書かれます。これにより先ほどの例は次のように書き換えることができます：
 * {anchorTerm mapInfixList}`(· + 5) <$> [1, 2, 3]` evaluates to {anchorTerm mapInfixList}`[6, 7, 8]`
 * {anchorTerm mapInfixOption}`toString <$> (some (List.cons 5 List.nil))` evaluates to {anchorTerm mapInfixOption}`some "[5]"`
 * {anchorTerm mapInfixListList}`List.reverse <$> [[1, 2, 3], [4, 5, 6]]` evaluates to {anchorTerm mapInfixListList}`[[3, 2, 1], [6, 5, 4]]`

{anchorTerm FunctorNonEmptyList}`NonEmptyList` に対する {anchorTerm FunctorNonEmptyList}`Functor` のインスタンスは {anchorName FunctorNonEmptyList}`map` 関数の設定を必要とします。

```anchor FunctorNonEmptyList
instance : Functor NonEmptyList where
  map f xs := { head := f xs.head, tail := f <$> xs.tail }
```
Here, {anchorTerm FunctorNonEmptyList}`map` uses the {anchorTerm FunctorNonEmptyList}`Functor` instance for {moduleName}`List` to map the function over the tail.
This instance is defined for {anchorTerm FunctorNonEmptyList}`NonEmptyList` rather than for {anchorTerm FunctorNonEmptyListA}`NonEmptyList α` because the argument type {anchorTerm FunctorNonEmptyListA}`α` plays no role in resolving the type class.
A {anchorTerm FunctorNonEmptyList}`NonEmptyList` can have a function mapped over it _no matter what the type of entries is_.
If {anchorTerm FunctorNonEmptyListA}`α` were a parameter to the class, then it would be possible to make versions of {anchorTerm FunctorNonEmptyList}`Functor` that only worked for {anchorTerm FunctorNonEmptyListA}`NonEmptyList Nat`, but part of being a functor is that {anchorName FunctorNonEmptyList}`map` works for any entry type.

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

Just as a {anchorName HashableSpec}`Hashable` instance that doesn't respect {moduleName}`BEq` is buggy, a {moduleName}`Functor` instance that moves around the data as it maps the function is also buggy.
For example, a buggy {moduleName}`Functor` instance for {moduleName}`List` might throw away its argument and always return the empty list, or it might reverse the list.
A bad {moduleName}`Functor` instance for {moduleName}`PPoint` might place {anchorTerm FunctorPPointBad}`f x` in both the {anchorName FunctorPPointBad}`x` and the {anchorName FunctorPPointBad}`y` fields, or swap them.
Specifically, {anchorName FunctorDef}`Functor` instances should follow two rules:
 1. Mapping the identity function should result in the original argument.
 2. Mapping two composed functions should have the same effect as composing their mapping.

More formally, the first rule says that {anchorTerm FunctorLaws}`id <$> x` equals {anchorTerm FunctorLaws}`x`.
The second rule says that {anchorTerm FunctorLaws}`map (fun y => f (g y)) x` equals {anchorTerm FunctorLaws}`map f (map g x)`.
The composition {anchorTerm compDef}`f ∘ g` can also be written {anchorTerm compDef}`fun y => f (g y)`.
These rules prevent implementations of {anchorName FunctorDef}`map` that move the data around or delete some of it.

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

 * Write an instance of {anchorTerm moreOps}`HAppend (List α) (NonEmptyList α) (NonEmptyList α)` and test it.
 * Implement a {anchorTerm FunctorLaws}`Functor` instance for the binary tree datatype.
