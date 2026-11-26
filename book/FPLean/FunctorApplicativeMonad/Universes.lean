module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Universes"

#doc (Manual) "宇宙" =>
%%%
tag := "universe-levels"
file := "Universes"
%%%

議論をシンプルにするために、本書ではこれまでLeanの重要な特徴である_宇宙_（universe）について触れてきませんでした。宇宙とは型を分類する型のことです。宇宙の例としては {anchorTerm TypeType}`Type` と {anchorTerm PropType}`Prop` の2つが良く知られています。{anchorTerm SomeTypes}`Type` は通常の型、例えば {anchorName SomeTypes}`Nat` ・{anchorTerm SomeTypes}`String` ・{anchorTerm SomeTypes}`Int → String × Char` ・{anchorTerm SomeTypes}`IO Unit` などを分類します。{anchorTerm PropType}`Prop` は {anchorTerm SomeTypes}`"nisse" = "elf"` や {anchorTerm SomeTypes}`3 > 2` のような真偽を表す命題を分類します。{anchorTerm PropType}`Prop` の型は {anchorTerm SomeTypes}`Type` です：
```anchor PropType
#check Prop
```
```anchorInfo PropType
Prop : Type
```

技術的な理由から、これら2つより上の宇宙が必要です。というのも {anchorTerm SomeTypes}`Type` はそれ自身を {anchorTerm SomeTypes}`Type` とすることができないからです。仮に出来てしまうと、論理的なパラドックスが構築できてしまい、Leanの定理証明器としての有用性を損なうことになります。

The formal argument for this is known as _Girard's Paradox_.
It is related to a better-known paradox known as _Russell's Paradox_, which was used to show that early versions of set theory were inconsistent.
In these set theories, a set can be defined by a property.
For example, one might have the set of all red things, the set of all fruit, the set of all natural numbers, or even the set of all sets.
Given a set, one can ask whether a given element is contained in it.
For instance, a bluebird is not contained in the set of all red things, but the set of all red things is contained in the set of all sets.
Indeed, the set of all sets even contains itself.

では「全ての『自分自身を含まない集合』の集合」は何を含むでしょうか？「全ての赤いものの集合」はそれ自身は赤くないため、先ほどの集合に含まれます。「全ての集合の集合」はそれ自身を含むので、先ほどの集合に含まれません。しかし、「全ての『自分自身を含まない集合』の集合」はそれ自身を含むでしょうか？もし自分自身を含んでいるのなら、「全ての『自分自身を含まない集合』の集合」には含まれないことになります。しかし、もし自分自身を含んでいないのなら、「全ての『自分自身を含まない集合』の集合」に含まれなければなりません。

これは矛盾であるため、最初の仮定のうち何かがが間違っていたことを示しています。特に、任意の性質を与えることで集合を構成できるようにするのは強力すぎます。これ以降の集合論では、このパラドックスを取り除くために集合の形成を制限しています。

依存型理論において {anchorTerm SomeTypes}`Type` に {anchorTerm SomeTypes}`Type` を割り当てるようにすると、関連したパラドックスを構築することができます。Leanが一貫した論理的基礎を持ち、数学の道具として使えることを保証するためには、{anchorTerm SomeTypes}`Type` はほかの型を持つ必要があります。この型を {anchorTerm SomeTypes}`Type 1` と呼びます：
```anchor TypeType
#check Type
```
```anchorInfo TypeType
Type : Type 1
```
Similarly, {anchorTerm Type1Type}`Type 1` is a {anchorTerm Type1Type}`Type 2`,
{anchorTerm Type2Type}`Type 2` is a {anchorTerm Type2Type}`Type 3`,
{anchorTerm Type3Type}`Type 3` is a {anchorTerm Type3Type}`Type 4`, and so forth.

Function types occupy the smallest universe that can contain both the argument type and the return type.
This means that {anchorTerm NatNatType}`Nat → Nat` is a {anchorTerm NatNatType}`Type`, {anchorTerm Fun00Type}`Type → Type` is a {anchorTerm Fun00Type}`Type 1`, and {anchorTerm Fun12Type}`Type 1 → Type 2` is a {anchorTerm Fun12Type}`Type 3`.

There is one exception to this rule.
If the return type of a function is a {anchorTerm PropType}`Prop`, then the whole function type is in {anchorTerm PropType}`Prop`, even if the argument is in a larger universe such as {anchorTerm SomeTypes}`Type` or even {anchorTerm SomeTypes}`Type 1`.
In particular, this means that predicates over values that have ordinary types are in {anchorTerm PropType}`Prop`.
For example, the type {anchorTerm FunPropType}`(n : Nat) → n = n + 0` represents a function from a {anchorTerm SomeTypes}`Nat` to evidence that it is equal to itself plus zero.
Even though {anchorTerm SomeTypes}`Nat` is in {anchorTerm SomeTypes}`Type`, this function type is in {anchorTerm FunPropType}`Prop` due to this rule.
Similarly, even though {anchorTerm SomeTypes}`Type` is in {anchorTerm SomeTypes}`Type 1`, the function type {anchorTerm FunTypePropType}`Type → 2 + 2 = 4` is still in {anchorTerm FunTypePropType}`Prop`.

# ユーザ定義型
%%%
tag := "inductive-type-universes"
%%%

Structures and inductive datatypes can be declared to inhabit particular universes.
Lean then checks whether each datatype avoids paradoxes by being in a universe that's large enough to prevent it from containing its own type.
For instance, in the following declaration, {anchorName MyList1}`MyList` is declared to reside in {anchorTerm SomeTypes}`Type`, and so is its type argument {anchorName MyList1}`α`:

```anchor MyList1
inductive MyList (α : Type) : Type where
  | nil : MyList α
  | cons : α → MyList α → MyList α
```
{anchorTerm MyList1Type}`MyList` itself is a {anchorTerm MyList1Type}`Type → Type`.
This means that it cannot be used to contain actual types, because then its argument would be {anchorTerm SomeTypes}`Type`, which is a {anchorTerm SomeTypes}`Type 1`:
```anchor myListNat1Err
def myListOfNat : MyList Type :=
  .cons Nat .nil
```
```anchorError myListNat1Err
Application type mismatch: The argument
  Type
has type
  Type 1
of sort `Type 2` but is expected to have type
  Type
of sort `Type 1` in the application
  MyList Type
```

{anchorName MyList2}`MyList` を更新して、その引数を {anchorTerm MyList2}`Type 1` にすると、今度はLeanによって定義が拒否されます：
```anchor MyList2
inductive MyList (α : Type 1) : Type where
  | nil : MyList α
  | cons : α → MyList α → MyList α
```
```anchorError MyList2
Invalid universe level in constructor `MyList.cons`: Parameter has type
  α
at universe level
  2
which is not less than or equal to the inductive type's resulting universe level
  1
```
このエラーは {anchorName MyList2}`α` 型を持つ {anchorTerm MyList2}`cons` の引数が {anchorName MyList2}`MyList` よりも大きな宇宙であるために発生します。{anchorName MyList2}`MyList` 自身を {anchorTerm SomeTypes}`Type 1` に配置することでこの問題は解決されますが、その代償として {anchorName MyList2}`MyList` 自身が {anchorTerm SomeTypes}`Type` であることを期待するコンテキストで使用する場合には不便になります。

あるデータ型が許容されるかどうかを規定する具体的な少々複雑です。一般的に言えば、データ型を引数の中で最大の宇宙と同じところから始めることが最も簡単です。もしLeanがその定義を拒否したら、宇宙のレベルを1つあげます。これで大体はうまくいきます。

# 宇宙多相
%%%
tag := "universe-polymorphism"
%%%

データ型を特定の宇宙で定義すると、コードが重複する可能性があります。{anchorName MyList1}`MyList` を {anchorTerm MyList1Type}`Type → Type` と定めることは、型自体のリストには使えないことを意味します。一方で {anchorTerm MyList15Type}`Type 1 → Type 1` と定めることは型のリストのリストには使えないことを意味します。この調子でデータ型をコピペして {anchorTerm SomeTypes}`Type` ・{anchorTerm SomeTypes}`Type 1` ・{anchorTerm Type2Type}`Type 2` ……のそれぞれの定義を作成するのではなく、_宇宙多相_（universe polymorphism）と呼ばれる機能を使用することで、これらの宇宙のいずれにでもインスタンス化できる単一の定義を記述することができます。

通常の多相型は、定義中の型を表すために変数を使用します。これによって、Leanはこの変数に異なる値を埋め込めるようになり、これらの定義が様々な型で使用できるようになります。同様に、宇宙多相は定義内の宇宙を変数で表すことができ、Leanはこの変数に異なる宇宙を埋め込めるようになり、様々な宇宙で使用できるようにします。型の変数が慣例的にギリシャ文字で命名されるのに対して、宇宙の引数は {lit}`u` ・{lit}`v` ・{lit}`w` と命名されます。

この {anchorName MyList3}`MyList` の定義では、特定の宇宙レベルを指定するのではなく、任意のレベルを表す変数 {anchorTerm MyList3}`u` を使用します。{anchorTerm SomeTypes}`Type` を使用したデータ型の場合、{anchorTerm MyList3}`u` は {lit}`0` となり、 {anchorTerm Fun12Type}`Type 3` を使用した場合、{anchorTerm MyList3}`u` は {lit}`3` となります：

```anchor MyList3
inductive MyList (α : Type u) : Type u where
  | nil : MyList α
  | cons : α → MyList α → MyList α
```

この定義により、{anchorName MyList3}`MyList` の同じ定義を使って、実際の自然数と自然数型そのもののの両方をそれぞれ格納できます：

```anchor myListOfNat3
def myListOfNumbers : MyList Nat :=
  .cons 0 (.cons 1 .nil)

def myListOfNat : MyList Type :=
  .cons Nat .nil
```
It can even contain itself:

```anchor myListOfList3
def myListOfList : MyList (Type → Type) :=
  .cons MyList .nil
```

It would seem that this would make it possible to write a logical paradox.
After all, the whole point of the universe system is to rule out self-referential types.
Behind the scenes, however, each occurrence of {anchorName MyList3}`MyList` is provided with a universe level argument.
In essence, the universe-polymorphic definition of {anchorName MyList3}`MyList` created a _copy_ of the datatype at each level, and the level argument selects which copy is to be used.
These level arguments are written with a dot and curly braces, so {anchorTerm MyListDotZero}`MyList.{0} : Type → Type`, {anchorTerm MyListDotOne}`MyList.{1} : Type 1 → Type 1`, and {anchorTerm MyListDotTwo}`MyList.{2} : Type 2 → Type 2`.

レベルの明示的に書くと、先ほどの例は以下のようになります：

```anchor myListOfList3Expl
def myListOfNumbers : MyList.{0} Nat :=
  .cons 0 (.cons 1 .nil)

def myListOfNat : MyList.{1} Type :=
  .cons Nat .nil

def myListOfList : MyList.{1} (Type → Type) :=
  .cons MyList.{0} .nil
```

宇宙多相の定義が引数として複数の型を取る場合、最大限に柔軟性を上げるために各引数に独自のレベル変数を与えると良いでしょう。例えば、1つのレベル引数を持つバージョンの {anchorName SumNoMax}`Sum` は次のように書くことができます：

```anchor SumNoMax
inductive Sum (α : Type u) (β : Type u) : Type u where
  | inl : α → Sum α β
  | inr : β → Sum α β
```
この定義は複数のレベルで使うことができます：

```anchor SumPoly
def stringOrNat : Sum String Nat := .inl "hello"

def typeOrType : Sum Type Type := .inr Nat
```
しかし、この場合両方の引数が同じ宇宙に存在している必要があります：
```anchor stringOrTypeLevels
def stringOrType : Sum String Type := .inr Nat
```
```anchorError stringOrTypeLevels
Application type mismatch: The argument
  Type
has type
  Type 1
of sort `Type 2` but is expected to have type
  Type
of sort `Type 1` in the application
  Sum String Type
```

このデータ型は、2つの型引数の宇宙レベルに異なる変数を割り当て、出来上がるデータ型がこの2つの型引数のうち大きいほうのものになるように宣言することで、より柔軟なものにすることができます：

```anchor SumMax
inductive Sum (α : Type u) (β : Type v) : Type (max u v) where
  | inl : α → Sum α β
  | inr : β → Sum α β
```
これにより、{anchorName SumMax}`Sum` を異なる宇宙からの引数で使うことができます：

```anchor stringOrTypeSum
def stringOrType : Sum String Type := .inr Nat
```

Leanにおいて、宇宙レベルが期待される位置では以下すべての指定が認められています：
 * A concrete level, like {lit}`0` or {lit}`1`
 * A variable that stands for a level, such as {anchorTerm SumMax}`u` or {anchorTerm SumMax}`v`
 * The maximum of two levels, written as {anchorTerm SumMax}`max` applied to the levels
 * A level increase, written with {anchorTerm someTrueProps}`+ 1`

## 宇宙多相的な定義の記述
%%%
tag := none
%%%

ここまで本書で定義されたデータ型はすべて {anchorTerm SomeTypes}`Type` であり、データとして最小の宇宙でした。{anchorName SomeTypes}`List` や {anchorName SumMax}`Sum` などのLeanの標準ライブラリの多相データ型を紹介する場合も、本書ではそれらの宇宙多相ではないバージョンを作成しました。実際には型レベルと型レベルでないプログラムの間でコードを再利用できるように宇宙多相を使用しています。

宇宙多相型を書く際には一般的なガイドラインがあります。まず、独立した型の引数は異なる宇宙変数を持つべきです。これにより多相定義をより多様な引数で使用できるようになり、コードの再利用の可能性が高まります。第二に、型全体は通常すべての宇宙変数の最大値以上になります。まずは小さい方から試してみてください。最後に、新しい型をできるだけ小さな宇宙に置くことでコンテキストによってはより柔軟に使用できるようになります。{anchorTerm SomeTypes}`Nat` や {anchorName SomeTypes}`String` のような多相でない型は {anchorTerm Type0Type}`Type 0` に直接置くと良いでしょう。

## {anchorTerm PropType}`Prop` と多相
%%%
tag := none
%%%


{anchorTerm SomeTypes}`Type` や {anchorTerm SomeTypes}`Type 1` などがプログラムやデータを分類する型を記述しているように、{anchorTerm PropType}`Prop` は論理命題を分類します。{anchorTerm PropType}`Prop` の型はある文が真であることの説得力のある根拠となるものを記述します。命題は多くの点で通常の型と似ています：どちらも帰納的に宣言でき、コンストラクタを持つことができ、関数を引数として取ることができます。しかし、データ型とは異なり、文が真であることを証明するためには_どの_根拠が提供されるかは一般的には重要ではなく、根拠が提供されているという_こと_だけが重要です。一方でプログラムにおいては、例えばそれが {anchorTerm SomeTypes}`Nat` を返すという事実だけでなく、それが_正しい_ {anchorTerm SomeTypes}`Nat` であることが非常に重要です。

{anchorTerm PropType}`Prop` は宇宙の階層の一番下にあり、{anchorTerm PropType}`Prop` の型は {anchorTerm SomeTypes}`Type` です。これは {anchorTerm PropType}`Prop` が {anchorTerm SomeTypes}`Nat` と同じ理由で {anchorName SomeTypes}`List` に引数として与えられることを意味します。命題のリストは {anchorTerm SomeTypes}`List Prop` 型を持ちます：

```anchor someTrueProps
def someTruePropositions : List Prop := [
  1 + 1 = 2,
  "Hello, " ++ "world!" = "Hello, world!"
]
```
宇宙の引数を埋めることで、{anchorTerm PropType}`Prop` が {anchorTerm SomeTypes}`Type` であることが明示的に示されます：

```anchor someTruePropsExp
def someTruePropositions : List.{0} Prop := [
  1 + 1 = 2,
  "Hello, " ++ "world!" = "Hello, world!"
]
```

裏側では、{anchorTerm PropType}`Prop` と {anchorTerm SomeTypes}`Type` は {anchorTerm SomeTypes}`Sort` という1つの階層に統合されています。{anchorTerm PropType}`Prop` は {anchorTerm sorts}`Sort 0` と同じであり、{anchorTerm Type0Type}`Type 0` は {anchorTerm sorts}`Sort 1` 、{anchorTerm SomeTypes}`Type 1` は {anchorTerm sorts}`Sort 2` です。実は、{anchorTerm sorts}`Type u` は {anchorTerm sorts}`Sort (u+1)` と同じです。通常Leanでプログラムを書く際には関係ありませんが、ときどきエラーメッセージで出てくることがあります。そしてこれが {anchorName sorts}`CoeSort` クラスの名前を説明します。さらに、{anchorTerm PropType}`Prop` を {anchorTerm sorts}`Sort 0` とすることで、新たな宇宙演算子が使えるようになります。{lit}`imax u v` と書かれる宇宙レベルは、{anchorTerm sorts}`v` が {lit}`0` の場合は {lit}`0` となり、それ以外では {anchorTerm sorts}`u` と {anchorTerm sorts}`v` の大きい方となります。これは {anchorTerm sorts}`Sort` と合わせることで、{anchorTerm PropType}`Prop` を返す関数の特別なルールを、{anchorTerm PropType}`Prop` と {anchorTerm SomeTypes}`Type` の宇宙間で可能な限り取りまわせるコードを書くときに使用することができます。

# 多相の実践
%%%
tag := none
%%%

本書の残りの部分では、多相データ型、構造体、クラスの定義はLeanの標準ライブラリと整合性をとるために、宇宙多相を使用します。これにより、{moduleName}`Functor` と {anchorName next}`Applicative` 、{anchorName next}`Monad` の各クラスは実際の定義と完全に一致するようになります。
