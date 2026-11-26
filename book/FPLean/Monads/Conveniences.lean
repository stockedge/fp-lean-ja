module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Monads.Conveniences"

#doc (Manual) "その他の便利な機能" =>
%%%
tag := "monads-conveniences"
file := "Additional-Conveniences"
%%%

# 引数の型の共有
%%%
tag := "shared-argument-types"
%%%

同じ型の引数を複数受け取る関数を定義する際に、両者を同じコロンの前に書くことができます。例えば、

```anchor equalHuhOld
def equal? [BEq α] (x : α) (y : α) : Option α :=
  if x == y then
    some x
  else
    none
```
は以下のように書くことができます。

```anchor equalHuhNew
def equal? [BEq α] (x y : α) : Option α :=
  if x == y then
    some x
  else
    none
```
これは型シグネチャが大きい際には特に役立ちます。

# ドット始まり記法
%%%
tag := "leading-dot-notation"
%%%

帰納型のコンストラクタはその型の名前空間の中に配置されます。これにより、異なる同種の帰納型に対して同じコンストラクタ名を使用することができますが、プログラムが冗長になる可能性があります。問題の帰納型が明確なコンテキストでは、コンストラクタ名の前にドットを付けることで、名前空間を省略することができます。Leanはこのコンストラクタ名を解決するために期待された型を使ってくれます。例えば、二分木をそっくりコピーする関数は次のように書くことができます：

```anchor mirrorOld
def BinTree.mirror : BinTree α → BinTree α
  | BinTree.leaf => BinTree.leaf
  | BinTree.branch l x r => BinTree.branch (mirror r) x (mirror l)
```
名前空間を省略することでプログラムが大幅に短くなりますが、その代償としてLeanのコンパイラが無いコードのレビューツール上などの状況下ではプログラムが読みにくくなります：

```anchor mirrorNew
def BinTree.mirror : BinTree α → BinTree α
  | .leaf => .leaf
  | .branch l x r => .branch (mirror r) x (mirror l)
```

どの名前空間を使うかが曖昧にしないために式の予想される型を使用することは、コンストラクタ以外の名前にも適用できます。{anchorName BinTreeEmpty}`BinTree.empty` が {anchorName BinTreeEmpty}`BinTree` を作成する代替方法として定義されている場合、ドット記法を用いることもできます：

```anchor BinTreeEmpty
def BinTree.empty : BinTree α := .leaf
```
```anchor emptyDot
#check (.empty : BinTree Nat)
```
```anchorInfo emptyDot
BinTree.empty : BinTree Nat
```

# orパターン
%%%
tag := "or-patterns"
%%%

{kw}`match` 式のような複数のパターンを許容するコンテキストでは、複数のパターンで結果の式を共有することができます。曜日を表す {anchorName Weekday}`Weekday` データ型は以下のようになります：

```anchor Weekday
inductive Weekday where
  | monday
  | tuesday
  | wednesday
  | thursday
  | friday
  | saturday
  | sunday
deriving Repr
```

ある日が週末かどうかをチェックするにはパターンマッチを使うことで実現できます：

```anchor isWeekendA
def Weekday.isWeekend (day : Weekday) : Bool :=
  match day with
  | Weekday.saturday => true
  | Weekday.sunday => true
  | _ => false
```
これについてすでに見たようにコンストラクタのドット記法で単純化できます：

```anchor isWeekendB
def Weekday.isWeekend (day : Weekday) : Bool :=
  match day with
  | .saturday => true
  | .sunday => true
  | _ => false
```
週末のパターンはどちらも同じ式 ({anchorName isWeekendC}`true`) を持つため、これらを1つにまとめることができます：

```anchor isWeekendC
def Weekday.isWeekend (day : Weekday) : Bool :=
  match day with
  | .saturday | .sunday => true
  | _ => false
```
引数に名前をつけないバージョンにすることでさらに単純化できます：

```anchor isWeekendD
def Weekday.isWeekend : Weekday → Bool
  | .saturday | .sunday => true
  | _ => false
```

この裏側では、結果の式は各パターンに対してただ複製されます。このことはパターンで変数を束縛できることを意味します。次の例では、{anchorName SumNames}`inl` と {anchorName SumNames}`inr` のコンストラクタを両方とも同じ型の値を含む直和型から取り除いています：

```anchor condense
def condense : α ⊕ α → α
  | .inl x | .inr x => x
```
結果の式は複製されるため、パターンによって束縛される変数が同じ型である必要はありません。複数の型に対して動作するオーバーロードされた関数を使用すると、異なる型の変数をバインドするパターンに対して動作する唯一の結果式を記述できます：

```anchor stringy
def stringy : Nat ⊕ Weekday → String
  | .inl x | .inr x => s!"It is {repr x}"
```
実用的には、すべてのパターンで共有されている変数のみが結果式で参照されます。というのも、その結果はすべてのパターンに対して成立しなければならないからです。{anchorName getTheNat}`getTheNat` では、{anchorName getTheNat}`n` だけがアクセス可能で、{anchorName getTheNat}`x` や {anchorName getTheNat}`y` を使おうとするとエラーになります。

```anchor getTheNat
def getTheNat : (Nat × α) ⊕ (Nat × β) → Nat
  | .inl (n, x) | .inr (n, y) => n
```
同様の定義で {anchorName getTheAlpha}`x` にアクセスしようとすると、2つ目のパターンには利用可能な {anchorName getTheAlpha}`x` が無いためエラーとなります：
```anchor getTheAlpha
def getTheAlpha : (Nat × α) ⊕ (Nat × α) → α
  | .inl (n, x) | .inr (n, y) => x
```
```anchorError getTheAlpha
Unknown identifier `x`
```

結果の式は本質的にはパターンマッチの各分岐にコピペされるため、意外な動作をすることがあります。例えば、結果式の {anchorName SumNames}`inr` バージョンは {anchorName getTheString}`str` のグローバル定義を参照するため、以下の定義が通ります：

```anchor getTheString
def str := "Some string"

def getTheString : (Nat × String) ⊕ (Nat × β) → String
  | .inl (n, str) | .inr (n, y) => str
```
この関数を両方のコンストラクタについて呼び出すと混乱するような動作が行われます。最初のケースでは、{anchorName getTheString}`β` がどの型であるべきかLeanに伝えるために型注釈が必要です：
```anchor getOne
#eval getTheString (.inl (20, "twenty") : (Nat × String) ⊕ (Nat × String))
```
```anchorInfo getOne
"twenty"
```
2番目のケースでは、グローバル定義が使われます：
```anchor getTwo
#eval getTheString (.inr (20, "twenty"))
```
```anchorInfo getTwo
"Some string"
```

orパターンを使うと、{anchorName isWeekendD}`Weekday.isWeekend` のように定義が大幅に簡略化され、わかりやすくなる定義も存在します。しかし混乱を招く挙動をする可能性があるため、特に複数の型の変数や変数の素集合からなる場合は慎重に使用することをお勧めします。
