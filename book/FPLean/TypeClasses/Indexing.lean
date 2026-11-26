module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Classes"

set_option pp.rawOnError true

#doc (Manual) "配列と添え字アクセス" =>
%%%
file := "Arrays-and-Indexing"
%%%


{ref "props-proofs-indexing"}[休憩の章] ではリスト内の要素を位置で検索するためのインデックス記法の使い方を説明しています。この構文も型クラスによって管理され、様々な異なる型に対して使うことができます。

# 配列
%%%
tag := "array-indexing"
%%%

例えば、Leanの配列は連結リストよりもはるかに効率的です。Leanでは、{anchorTerm arrVsList}`Array α` 型は {anchorName arrVsList}`α` 型の値を保持する可変長配列であり、Javaの {java}`ArrayList` 、C++の {cpp}`std::vector` 、Rustの {rust}`Vec` などにとても近いものです。コンストラクタ {anchorName arrVsList}`cons` を使用するたびにポインタのインダイレクトが発生する {anchorTerm arrVsList}`List` とは異なり、配列は連続したメモリ領域を占有します。これはプロセッサのキャッシュとかなり相性が良いです。また、配列の値を検索する時間は一定ですが、連結リストの値を検索する時間はアクセスしたい添え字に比例します。

In pure functional languages like Lean, it is not possible to mutate a given position in a data structure.
Instead, a copy is made that has the desired modifications.
However, copying is not always necessary: the Lean compiler and runtime contain an optimization that can allow modifications to be implemented as mutations behind the scenes when there is only a single unique reference to an array.

配列はリストと同じように記述しますが、先頭に {lit}`#` を付ける必要があります：

```anchor northernTrees
def northernTrees : Array String :=
  #["sloe", "birch", "elm", "oak"]
```
The number of values in an array can be found using {anchorName arrVsList}`Array.size`.
For instance, {anchorTerm northernTreesSize}`northernTrees.size` evaluates to {anchorTerm northernTreesSize}`4`.
For indices that are smaller than an array's size, indexing notation can be used to find the corresponding value, just as with lists.
That is, {anchorTerm northernTreesTwo}`northernTrees[2]` evaluates to {anchorTerm northernTreesTwo}`"elm"`.
Similarly, the compiler requires a proof that an index is in bounds, and attempting to look up a value outside the bounds of the array results in a compile-time error, just as with lists.
For instance, {anchorTerm northernTreesEight}`northernTrees[8]` results in:
```anchorError northernTreesEight
failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
⊢ 8 < northernTrees.size
```

# 空でないリスト
%%%
tag := "non-empty-list-indexing"
%%%

空でないリストを表すデータ型は、リストの先頭のフィールドと、その後ろに続くフィールドとして空である可能性もある普通のリストを持つ構造体として定義できます：

```anchor NonEmptyList
structure NonEmptyList (α : Type) : Type where
  head : α
  tail : List α
```
For example, the non-empty list {moduleName}`idahoSpiders` (which contains some spider species native to the US state of Idaho) consists of {anchorTerm firstSpider}`"Banded Garden Spider"` followed by four other spiders, for a total of five spiders:

```anchor idahoSpiders
def idahoSpiders : NonEmptyList String := {
  head := "Banded Garden Spider",
  tail := [
    "Long-legged Sac Spider",
    "Wolf Spider",
    "Hobo Spider",
    "Cat-faced Spider"
  ]
}
```

再帰関数でこのリストの特定のインデックスの値を調べるには3つの可能性を考慮する必要があります：
 1. The index is {anchorTerm NEListGetHuh}`0`, in which case the head of the list should be returned.
 2. The index is {anchorTerm NEListGetHuh}`n + 1` and the tail is empty, in which case the index is out of bounds.
 3. The index is {anchorTerm NEListGetHuh}`n + 1` and the tail is non-empty, in which case the function can be called recursively on the tail and {anchorTerm NEListGetHuh}`n`.

例えば、{moduleName}`Option` を返すルックアップ関数は次のように書くことができます：

```anchor NEListGetHuh
def NonEmptyList.get? : NonEmptyList α → Nat → Option α
  | xs, 0 => some xs.head
  | {head := _, tail := []}, _ + 1 => none
  | {head := _, tail := h :: t}, n + 1 => get? {head := h, tail := t} n
```
Each case in the pattern match corresponds to one of the possibilities above.
The recursive call to {anchorName NEListGetHuh}`get?` does not require a {moduleName}`NonEmptyList` namespace qualifier because the body of the definition is implicitly in the definition's namespace.
Another way to write this function uses a list lookup {anchorTerm NEListGetHuhList}`xs.tail[n]?` when the index is greater than zero:

```anchor NEListGetHuhList
def NonEmptyList.get? : NonEmptyList α → Nat → Option α
  | xs, 0 => some xs.head
  | xs, n + 1 => xs.tail[n]?
```

リストの要素が1つの場合、{anchorTerm nats}`0` だけが有効なインデックスです。リストの要素が2つの場合、{anchorTerm nats}`0` と {anchorTerm nats}`1` の両方が有効なインデックスです。リストの要素が3つの場合、 {anchorTerm nats}`0` 、{anchorTerm nats}`1` 、{anchorTerm nats}`2` が有効なインデックスです。言い換えると、空でないリストへの有効なインデックスはリストの長さ未満の自然数であり、末尾のリストの長さ以下です。

添え字が許容されることの根拠を見つけるために使用されるタクティクによって整数についての不等式を解くことができますが、{moduleName}`NonEmptyList.inBounds` という名前については何も知らないため、添え字が範囲内であることの意味の定義は {kw}`abbrev` として書かれなければなりません：

```anchor inBoundsNEList
abbrev NonEmptyList.inBounds (xs : NonEmptyList α) (i : Nat) : Prop :=
  i ≤ xs.tail.length
```
この関数は真または偽となるような命題を返します。例えば、{anchorTerm spiderBoundsChecks}`2` は {moduleName}`idahoSpiders` の範囲内ですが、{anchorTerm spiderBoundsChecks}`5` は範囲外です：

```anchor spiderBoundsChecks
theorem atLeastThreeSpiders : idahoSpiders.inBounds 2 := by decide

theorem notSixSpiders : ¬idahoSpiders.inBounds 5 := by decide
```
論理否定演算子の優先順位は非常に低いため、{anchorTerm spiderBoundsChecks}`¬idahoSpiders.inBounds 5` は {anchorTerm spiderBoundsChecks'}`¬(idahoSpiders.inBounds 5)` と等価です。


この事実を利用して、添え字が有効であるという根拠を必要とするルックアップ関数を書くことができます。またコンパイル時の根拠をチェックする処理をリストの関数に委譲することで {moduleName}`Option` を返す必要もなくなります：

```anchor NEListGet
def NonEmptyList.get (xs : NonEmptyList α)
    (i : Nat) (ok : xs.inBounds i) : α :=
  match i with
  | 0 => xs.head
  | n + 1 => xs.tail[n]
```
もちろん、同じ根拠を使うことができる標準ライブラリ関数に委譲するのではなく、根拠を直接使うようにこの関数を書くことも可能です。これには本書で後述する証明や命題を扱うテクニックが必要です。


# オーバーロードされた添え字アクセス
%%%
tag := "overloading-indexing"
%%%

Indexing notation for a collection type can be overloaded by defining an instance of the {anchorName GetElem}`GetElem` type class.
For the sake of flexibility, {anchorName GetElem}`GetElem` has four parameters:
 * The type of the collection
 * The type of the index
 * The type of elements that are extracted from the collection
 * A function that determines what counts as evidence that the index is in bounds

要素の型と根拠の関数はどちらも出力パラメータになっています。{anchorName GetElem}`GetElem` には {anchorName GetElem}`getElem` というメソッドが1つだけあり、コレクションの値、インデックスの値、インデックスが範囲内にあることを示す根拠を引数として受け取り、要素を返します：

```anchor GetElem
class GetElem
    (coll : Type)
    (idx : Type)
    (item : outParam Type)
    (inBounds : outParam (coll → idx → Prop)) where
  getElem : (c : coll) → (i : idx) → inBounds c i → item
```

{anchorTerm GetElemNEList}`NonEmptyList α` の場合、3つのパラメータは以下になります：
 * The collection is {anchorTerm GetElemNEList}`NonEmptyList α`
 * Indices have type {anchorName GetElemNEList}`Nat`
 * The type of elements is {anchorName GetElemNEList}`α`
 * An index is in bounds if it is less than or equal to the length of the tail

実は、{anchorTerm GetElemNEList}`GetElem` のインスタンスは {anchorTerm GetElemNEList}`NonEmptyList.get` から直接与えられます：

```anchor GetElemNEList
instance : GetElem (NonEmptyList α) Nat α NonEmptyList.inBounds where
  getElem := NonEmptyList.get
```
With this instance, {anchorTerm GetElemNEList}`NonEmptyList` becomes just as convenient to use as {moduleName}`List`.
Evaluating {anchorTerm firstSpider}`idahoSpiders.head` yields {anchorTerm firstSpider}`"Banded Garden Spider"`, while {anchorTerm tenthSpider}`idahoSpiders[9]` leads to the compile-time error:
```anchorError tenthSpider
failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
⊢ idahoSpiders.inBounds 9
```

Because both the collection type and the index type are input parameters to the {anchorTerm ListPosElem}`GetElem` type class, new types can be used to index into existing collections.
The positive number type {anchorTerm ListPosElem}`Pos` is a perfectly reasonable index into a {anchorTerm ListPosElem}`List`, with the caveat that it cannot point at the first entry.
The following instance of {anchorTerm ListPosElem}`GetElem` allows {anchorTerm ListPosElem}`Pos` to be used just as conveniently as {moduleName}`Nat` to find a list entry:

```anchor ListPosElem
instance : GetElem (List α) Pos α
    (fun list n => list.length > n.toNat) where
  getElem (xs : List α) (i : Pos) ok := xs[i.toNat]
```

また、数値以外の添え字を使うこともできます。例えば、{moduleName}`Bool` について、{moduleName}`false` を{anchorTerm PPointBoolGetElem}`x` に、{moduleName}`true` を {anchorTerm PPointBoolGetElem}`y` に対応付けることで、点のフィールドを選択するために使用することができます。

```anchor PPointBoolGetElem
instance : GetElem (PPoint α) Bool α (fun _ _ => True) where
  getElem (p : PPoint α) (i : Bool) _ :=
    if not i then p.x else p.y
```
このケースにおいて、論理値がれっきとした添え字にになっています。そしてすべての {moduleName}`Bool` は有限であるため、根拠は恒真な命題 {moduleName}`True` になります。
