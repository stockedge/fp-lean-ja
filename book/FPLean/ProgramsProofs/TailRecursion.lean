module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.ProgramsProofs.TCO"

#doc (Manual) "末尾再帰" =>
%%%
tag := "tail-recursion"
file := "Tail-Recursion"
%%%

Leanの {kw}`do` 記法によって {kw}`for` や {kw}`while` などの伝統的な繰り返し構文が使えるようになりますが、裏ではこれらの構文は再帰関数の呼び出しに変換されています。ほとんどのプログラミング言語では、再帰関数はループに対して重要な欠点を持っています：ループはスタック上の領域を消費しませんが、再帰関数は再帰呼び出しの数に比例してスタック領域を消費します。スタック領域は一般的に限られているため、再帰関数として自然に表現されるアルゴリズムを、明示的に可変で割り当てられたヒープ領域でのループに書き直す必要がしばしばあります。

関数型プログラミングではその逆が一般的です。可変状態を持つループとして自然に表現されるプログラムはスタック領域を消費するかもしれませんが、再帰関数に書き換えれば高速に実行できます。これは関数型プログラミング言語の重要な側面によるものです：すなわち_末尾呼び出しの除去_（tail-call elimination）です。末尾呼び出しとはある関数から別の関数への呼び出しの中でも、呼び出し時に新しいスタックフレームをプッシュするのではなく、現在のスタックフレームに置き換えることで通常のジャンプにコンパイルできるものを指します。

末尾呼び出しの除去は単なるオプショナルな最適化ではありません。その存在は効率的な関数型コードを書くための基礎的な部分です。この機能が有用であるためには、信頼できるものでなければなりません。プログラマは確実に末尾呼び出しを特定できなければならず、コンパイラによる末尾呼び出しの除去が信頼できなければなりません。

関数 {anchorName NonTailSum}`NonTail.sum` は {anchorName NonTailSum}`Nat` のリストの内容を加算します：

```anchor NonTailSum
def NonTail.sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs
```
この関数をリスト {anchorTerm NonTailSumOneTwoThree}`[1, 2, 3]` に適用すると、次のような評価のステップの流れになります：
```anchorEvalSteps NonTailSumOneTwoThree
NonTail.sum [1, 2, 3]
===>
1 + (NonTail.sum [2, 3])
===>
1 + (2 + (NonTail.sum [3]))
===>
1 + (2 + (3 + (NonTail.sum [])))
===>
1 + (2 + (3 + 0))
===>
1 + (2 + 3)
===>
1 + 5
===>
6
```
この評価ステップにおいて、括弧は {anchorName NonTailSumOneTwoThree}`NonTail.sum` の再帰呼び出しを示しています。言い換えると、3つの数値を足すには、このプログラムは最初にリストが空でないことをチェックしなければなりません。リストの先頭（{anchorTerm NonTailSumOneTwoThree}`1`）とリストの後続の和を足すには、まずリストの後続の和を計算する必要があります：
```anchorEvalStep NonTailSumOneTwoThree 1
1 + (NonTail.sum [2, 3])
```
しかし、リストの後続の和を計算するためには、プログラムはそれが空かどうかをチェックしなければなりません。そしてこれは空ではなく、後続のリストの先頭は {anchorTerm NonTailSumOneTwoThree}`2` です。上記の結果のステップでは {anchorTerm NonTailSumOneTwoThree}`NonTail.sum [3]` の結果が返ることを待ちます：
```anchorEvalStep NonTailSumOneTwoThree 2
1 + (2 + (NonTail.sum [3]))
```
実行時の呼び出しのスタックの要点は、値 {anchorTerm NonTailSumOneTwoThree}`1` ・{anchorTerm NonTailSumOneTwoThree}`2` ・{anchorTerm NonTailSumOneTwoThree}`3` とそれらを再帰呼び出しの結果に加算する命令を追跡することです。再帰呼び出しが完了すると、制御が呼び出しを行ったスタックフレームに戻り、加算の各ステップが実行されます。リストの先頭とそれらの加算の命令を格納した領域は解放されません；これはリストの長さに比例した領域を占めます。

関数 {anchorName TailSum}`Tail.sum` も {anchorName TailSum}`Nat` のリストの内容を加算します：

```anchor TailSum
def Tail.sumHelper (soFar : Nat) : List Nat → Nat
  | [] => soFar
  | x :: xs => sumHelper (x + soFar) xs

def Tail.sum (xs : List Nat) : Nat :=
  Tail.sumHelper 0 xs
```
これをリスト {anchorTerm TailSumOneTwoThree}`[1, 2, 3]` に適用すると、次のような評価の流れになります：
```anchorEvalSteps TailSumOneTwoThree
Tail.sum [1, 2, 3]
===>
Tail.sumHelper 0 [1, 2, 3]
===>
Tail.sumHelper (0 + 1) [2, 3]
===>
Tail.sumHelper 1 [2, 3]
===>
Tail.sumHelper (1 + 2) [3]
===>
Tail.sumHelper 3 [3]
===>
Tail.sumHelper (3 + 3) []
===>
Tail.sumHelper 6 []
===>
6
```
内部の補助関数は自分自身を再帰的に呼び出しますが、最終的な結果を計算するために何も覚えておく必要はありません。{anchorName TailSum}`Tail.sumHelper` の中間呼び出しは再帰呼び出しの結果をそのまま返すだけであるため、{anchorName TailSum}`Tail.sumHelper` が基本ケースに到達すると制御を直接 {anchorName TailSum}`Tail.sum` に戻すことができます。つまり、{anchorName TailSum}`Tail.sumHelper` を再帰的に呼び出すたびに1つのスタックフレームを再利用することができます。末尾呼び出しの除去とはまさにこのスタックフレームの再利用のことであり、{anchorName TailSum}`Tail.sumHelper` は_末尾再帰関数_と呼ばれます。

{anchorName TailSum}`Tail.sumHelper` の最初の引数にはコールスタックで追跡すべき情報がすべて含まれています。すなわち、遭遇してきた数値をすべて加算した値です。各再帰呼び出しでは、コールスタックに新しい情報を追加するのではなく、この引数が新しい情報で更新されます。コールスタックの情報を置き換える {anchorName TailSum}`soFar` のような引数は_アキュムレータ_（accumulator）と呼ばれます。

この記事を書いている時点と筆者のコンピュータでは、216,856以上の要素を持つリストを渡すと、{anchorName NonTailSum}`NonTail.sum` はスタックオーバーフローでクラッシュします。一方で、{anchorName TailSum}`Tail.sum` は100,000,000個の要素を持つリストでもスタックオーバーフローを起こすことなく合計を計算することができます。{anchorName TailSum}`Tail.sum` の実行中に新しいスタックフレームをプッシュする必要がないため、現在のリストを保持する可変な変数を持つ {kw}`while` ループと完全に等価です。再帰呼び出しの度に、スタック上の関数の引数はリストの次のノードに置き換えられます。


# 末尾位置と非末尾位置
%%%
tag := "tail-positions"
%%%

{anchorName TailSum}`Tail.sumHelper` が末尾再帰である理由は、再帰呼び出しが_末尾の位置_にあるからです。非形式的には、関数呼び出しが末尾の位置にあるのは、呼び出し元が戻り値を変更する必要がなく、そのまま返す場合です。より形式的には、末尾位置は式に対して明示的に定義することができます。

もし {kw}`match` 式が末尾の位置であれば、その各ブランチも末尾の位置となります。一度 {kw}`match` がブランチを選択すると、制御はすぐにそのブランチに進みます。同様に、{kw}`if` 式が末尾にある場合、{kw}`if` 式の両方のブランチも末尾の位置となります。最後に、{kw}`let` 式が末尾にある場合は、その本体も末尾となります。

これ以外の他のすべての位置は末尾の位置とはなりません。関数やコンストラクタの引数は末尾の位置ではありません。なぜなら、評価は引数の値に適用される関数やコンストラクタを追跡しなければならないからです。内部関数の本体も末尾の位置ではありません。というのも制御が渡されないかもしれないからです：すなわち、関数の本体は関数が呼び出されるまで評価されないからです。同様に、関数型の本体も末尾の位置ではありません。{lit}`E` in {lit}`(x : α) → E` を評価するためには、結果として得られる型が {lit}`(x : α) → ...` で囲まれていることを追跡する必要があります。

{anchorName NonTailSum}`NonTail.sum` では、再帰呼び出しは {anchorTerm NonTailSum}`+` の引数であるため末尾の位置ではありません。{anchorName TailSum}`Tail.sumHelper` ではパターンマッチ（これ自体が関数の本体である）の直下であるため、この再帰呼び出しは末尾の位置です。

この記事を書いている時点では、Leanは再帰関数内の直接の末尾呼び出しのみを除去します。つまり、ある関数 {lit}`f` の定義における {lit}`f` への末尾呼び出しは除去されますが、他の関数 {lit}`g` への末尾呼び出しは除去されません。スタックフレームを節約して他の関数への末尾呼び出しを除去することは可能ですが、Leanではまだ実装されていません。

# リストの反転
%%%
tag := "reversing-lists-tail-recursively"
%%%

関数 {anchorName NonTailReverse}`NonTail.reverse` は各サブリストの先頭を結果の末尾に追加することでリストを反転させます：

```anchor NonTailReverse
def NonTail.reverse : List α → List α
  | [] => []
  | x :: xs => reverse xs ++ [x]
```
これを {anchorTerm NonTailReverseSteps}`[1, 2, 3]` に使用して反転させると、次のような評価の流れになります：
```anchorEvalSteps NonTailReverseSteps
NonTail.reverse [1, 2, 3]
===>
(NonTail.reverse [2, 3]) ++ [1]
===>
((NonTail.reverse [3]) ++ [2]) ++ [1]
===>
(((NonTail.reverse []) ++ [3]) ++ [2]) ++ [1]
===>
(([] ++ [3]) ++ [2]) ++ [1]
===>
([3] ++ [2]) ++ [1]
===>
[3, 2] ++ [1]
===>
[3, 2, 1]
```

末尾再帰版では各ステップでのアキュムレータに対して {lit}`· ++ [x]` の代わりに {lit}`x :: ·` を用います：

```anchor TailReverse
def Tail.reverseHelper (soFar : List α) : List α → List α
  | [] => soFar
  | x :: xs => reverseHelper (x :: soFar) xs

def Tail.reverse (xs : List α) : List α :=
  Tail.reverseHelper [] xs
```
これは {anchorName NonTailReverse}`NonTail.reverse` で計算している間に各スタックフレームに保存されたコンテキストが基本ケースに至って初めて適用されるためです。コンテキストの各「記憶された」断片は、後入れ先出しの順に実行されます。一方で、アキュムレータ渡し版では、以下の簡約ステップの流れからわかるように、元の基本ケースではなくリストの最初の要素からアキュムレータを更新します：
```anchorEvalSteps TailReverseSteps
Tail.reverse [1, 2, 3]
===>
Tail.reverseHelper [] [1, 2, 3]
===>
Tail.reverseHelper [1] [2, 3]
===>
Tail.reverseHelper [2, 1] [3]
===>
Tail.reverseHelper [3, 2, 1] []
===>
[3, 2, 1]
```
つまり、非末尾再帰版は基本ケースから開始し、対象のリストを右から左に走査して再帰の結果を更新します。これらのリストの要素は先入先出の順序でアキュムレータに影響を与えます。アキュムレータを使用する末尾再帰版はリストの先頭から開始し、リストを左から右へ走査し、アキュムレータの初期値を更新します。

加算は可換であるため、{anchorName TailSum}`Tail.sum` ではこの点を考慮する必要はありません。リストの結合は可換ではないため、逆方向に実行しても同じ効果を持つ演算を見つけるように注意しなければなりません。{anchorName NonTailReverse}`NonTail.reverse` の再帰の結果の後に {anchorTerm NonTailReverse}`[x]` を追加することは、反転されたリストの先頭に {anchorName NonTailReverse}`x` を追加することに似ています。

# 複数の再帰呼び出し
%%%
tag := "multiple-call-tail-recursion"
%%%

{anchorName mirrorNew (module := Examples.Monads.Conveniences)}`BinTree.mirror` の定義では、2つの再帰呼び出しがあります：

```anchor mirrorNew (module := Examples.Monads.Conveniences)
def BinTree.mirror : BinTree α → BinTree α
  | .leaf => .leaf
  | .branch l x r => .branch (mirror r) x (mirror l)
```
Just as imperative languages would typically use a while loop for functions like {anchorName NonTailReverse}`reverse` and {anchorName NonTailSum}`sum`, they would typically use recursive functions for this kind of traversal.
This function cannot be straightforwardly rewritten to be tail recursive using accumulator-passing style, at least not using the techniques presented in this book.

Typically, if more than one recursive call is required for each recursive step, then it will be difficult to use accumulator-passing style.
This difficulty is similar to the difficulty of rewriting a recursive function to use a loop and an explicit data structure, with the added complication of convincing Lean that the function terminates.
However, as in {anchorName mirrorNew (module:=Examples.Monads.Conveniences)}`BinTree.mirror`, multiple recursive calls often indicate a data structure that has a constructor with multiple recursive occurrences of itself.
In these cases, the depth of the structure is often logarithmic with respect to its overall size, which makes the tradeoff between stack and heap less stark.
There are systematic techniques for making these functions tail-recursive, such as using _continuation-passing style_ and _defunctionalization_, but they are outside the scope of this book.

# 演習問題
%%%
tag := "tail-recursion-exercises"
%%%

以下の非末尾再帰関数をそれぞれアキュムレータを渡すスタイルの末尾再帰関数に変換してください：


```anchor NonTailLength
def NonTail.length : List α → Nat
  | [] => 0
  | _ :: xs => NonTail.length xs + 1
```


```anchor NonTailFact
def NonTail.factorial : Nat → Nat
  | 0 => 1
  | n + 1 => factorial n * (n + 1)
```

{anchorName NonTailFilter}`NonTail.filter` の変換では、末尾再帰によって一定のスタック領域と入力リストの長さに線形な時間を要するプログラムになるはずです。オリジナルに対して一定のオーバーヘッドは許容されます：

```anchor NonTailFilter
def NonTail.filter (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    if p x then
      x :: filter p xs
    else
      filter p xs
```
