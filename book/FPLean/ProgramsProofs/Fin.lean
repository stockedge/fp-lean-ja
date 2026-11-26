module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.ProgramsProofs.Fin"

#doc (Manual) "有界な数" =>
%%%
tag := "Fin"
file := "Bounded-Numbers"
%%%

{anchorName sundries}`Array` と {anchorName sundries}`Nat` についての {anchorTerm sundries}`GetElem` インスタンスは与えられた {anchorName sundries}`Nat` が配列よりも小さいことの証明を要求します。実際には、これらの証明はインデックスと一緒に関数に渡されることが多いです。インデックスと証明を別々に渡すのではなく、{anchorName Fin}`Fin` という型を使うことで、インデックスと証明を1つの値にまとめることができます。これによりコードはさらに読みやすくなります。

型 {anchorTerm sundries}`Fin n` は {anchorName sundries}`n` 未満の数を表します。つまり、{anchorTerm sundries}`Fin 3` は {anchorTerm sundries}`0` ・{anchorTerm sundries}`1` ・{anchorTerm sundries}`2` を表し、{anchorTerm sundries}`Fin 0` は全く値を持ちません。{anchorTerm sundries}`Fin n` はある {anchorName Fin}`Nat` とそれが {anchorName sundries}`n` より小さいことの証明を含む構造体であるため、{anchorName Fin}`Fin` の定義は {anchorName sundries}`Subtype` に似ています：

```anchor Fin
structure Fin (n : Nat) where
  val  : Nat
  isLt : LT.lt val n
```

Lean は {anchorName Fin}`Fin` の値を数値として便利に使うために {anchorName sundries}`ToString` と {anchorName sundries}`OfNat` のインスタンスを有しています。つまり、{anchorTerm fiveFinEight}`#eval (5 : Fin 8)` の結果は {lit}`{val := 5, isLt := _}` ではなく {anchorInfo fiveFinEight}`5` です。

与えた数値がその範囲より大きい場合に {anchorName sundries}`OfNat` インスタンスは失敗ではなく範囲の値によるその値の剰余の {anchorName Fin}`Fin` を返します。つまり {anchorTerm finOverflow}`#eval (45 : Fin 10)` はコンパイルエラーにならずに {anchorInfo finOverflow}`5` となります。

戻り値の型において、見つかったインデックスとして返される {anchorName Fin}`Fin` はそれが見つかったデータ構造との関連をより明確にします。{ref "proving-termination"}[前節] での {anchorName ArrayFind}`Array.find` はその有効性に関する情報が失われているため、そのインデックスを使って配列検索がすぐには実行できません。より具体的な型によって、プログラムを著しく複雑にすることなく使用できる値が返されます：

```anchor ArrayFindHelper
def findHelper (arr : Array α) (p : α → Bool) (i : Nat) :
    Option (Fin arr.size × α) :=
  if h : i < arr.size then
    let x := arr[i]
    if p x then
      some (⟨i, h⟩, x)
    else findHelper arr p (i + 1)
  else none
```

```anchor ArrayFind
def Array.find (arr : Array α) (p : α → Bool) : Option (Fin arr.size × α) :=
  findHelper arr p 0
```

# 演習問題
%%%
tag := "Fin-exercises"
%%%

与えられた値の1つ大きい数値が範囲内であればその {anchorName nextThreeFin}`Fin` を、そうでなければ {anchorName ArrayFindHelper}`none` を返す関数 {anchorTerm exercise}`Fin.next? : Fin n → Option (Fin n)` を書いてください。これが以下に対して
```anchor nextThreeFin
#eval (3 : Fin 8).next?
```
以下を出力することを確かめてください。
```anchorInfo nextThreeFin
some 4
```
また以下に対して
```anchor nextSevenFin
#eval (7 : Fin 8).next?
```
以下を出力し、
```anchorInfo nextSevenFin
none
```
