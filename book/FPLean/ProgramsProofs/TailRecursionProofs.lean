module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.ProgramsProofs.TCO"

#doc (Manual) "同値の証明" =>
%%%
tag := "proving-tail-rec-equiv"
file := "Proving-Equivalence"
%%%

あるプログラムを末尾再帰とアキュムレータを使うように書き直すと、元のプログラムとはかなり異なった見た目になることがあります。オリジナルの再帰関数の方が大抵理解しやすいですが、実行時にスタックを使い果たしてしまう危険性があります。両方のバージョンのプログラムをいくつかの例でテストして単純なバグを取り除いた後に、証明を使ってこれらのプログラムが同値であることをはっきりと示すことができます。

# {lit}`sum` の等価の証明
%%%
tag := "proving-sum-equal"
%%%

{lit}`sum` についてこの両方のバージョンが等しいことを証明するには、まずスタブの証明で定理の文を書き始めます：
```anchor sumEq0
theorem non_tail_sum_eq_tail_sum : NonTail.sum = Tail.sum := by
  skip
```
想定されるようにLeanは未解決のゴールを表示します：
```anchorError sumEq0
unsolved goals
⊢ NonTail.sum = Tail.sum
```

{anchorName sumEq0}`NonTail.sum` と {anchorName sumEq0}`Tail.sum` は定義上同値ではないため、ここでは {kw}`rfl` タクティクを使うことはできません。しかし、関数が等しいと言えるのは定義上の同値だけではありません。同じ入力に対して同じ出力を生成することを証明することで、2つの関数が等しいことを証明することも可能です。言い換えると、$`f = g` はすべての可能な入力 $`x` に対して $`f(x) = g(x)` を示すことで証明できます。この原理は_関数の外延性_（function extensionality）と呼ばれます。関数の外延性はまさに {anchorName sumEq0}`NonTail.sum` が {anchorName sumEq0}`Tail.sum` と等しいことを説明します：どちらも数値のリストを合計を計算するからです。

Leanのタクティク言語では、関数の外延性は {anchorTerm sumEq1}`funext` を使うことで呼び出され、その後に任意の引数に使われる名前が続きます。この任意の引数はコンテキスト中に仮定として追加され、ゴールはこの引数に適用される関数が等しいことの証明を要求するものへと変化します：
```anchor sumEq1
theorem non_tail_sum_eq_tail_sum : NonTail.sum = Tail.sum := by
  funext xs
```
```anchorError sumEq1
unsolved goals
xs : List Nat
⊢ NonTail.sum xs = Tail.sum xs
```

このゴールは引数 {anchorName sumEq1}`xs` の帰納法によって証明できます。どちらの {lit}`sum` 関数も、空のリストに適用すると基底ケースに対応する {anchorTerm TailSum}`0` を返します。入力リストの先頭に数値を追加すると、両方の関数でその数値を計算結果に加算します。これは帰納法のステップに対応します。{anchorTerm sumEq2a}`induction` タクティクを実行すると、2つのゴールが得られます：
```anchor sumEq2a
theorem non_tail_sum_eq_tail_sum : NonTail.sum = Tail.sum := by
  funext xs
  induction xs with
  | nil => skip
  | cons y ys ih => skip
```
```anchorError sumEq2a
unsolved goals
case nil
⊢ NonTail.sum [] = Tail.sum []
```
```anchorError sumEq2b
unsolved goals
case cons
y : Nat
ys : List Nat
ih : NonTail.sum ys = Tail.sum ys
⊢ NonTail.sum (y :: ys) = Tail.sum (y :: ys)
```

{anchorName sumEq3}`nil` に対応する基底ケースは {anchorTerm sumEq3}`rfl` を使って解決できます。というのも、どちらの関数も空のリストを渡すと {anchorTerm TailSum}`0` を返すからです：
```anchor sumEq3
theorem non_tail_sum_eq_tail_sum : NonTail.sum = Tail.sum := by
  funext xs
  induction xs with
  | nil => rfl
  | cons y ys ih => skip
```

帰納法のステップを解く最初のステップはゴールを単純化することで、{anchorTerm sumEq4}`simp` によって {anchorName sumEq4}`NonTail.sum` と {anchorName sumEq4}`Tail.sum` を展開します：
```anchor sumEq4
theorem non_tail_sum_eq_tail_sum : NonTail.sum = Tail.sum := by
  funext xs
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [NonTail.sum, Tail.sum]
```
```anchorError sumEq4
unsolved goals
case cons
y : Nat
ys : List Nat
ih : NonTail.sum ys = Tail.sum ys
⊢ y + NonTail.sum ys = Tail.sumHelper 0 (y :: ys)
```
{anchorName sumEq5}`Tail.sum` を展開することで処理が {anchorName sumEq5}`Tail.sumHelper` に即座に委譲されていることがわかり、これもまた単純化されるべきです：
```anchor sumEq5
theorem non_tail_sum_eq_tail_sum : NonTail.sum = Tail.sum := by
  funext xs
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [NonTail.sum, Tail.sum, Tail.sumHelper]
```
これらによって、ゴールでは {anchorName TailSum}`sumHelper` の計算のステップが進み、アキュムレータに {anchorName sumEq5}`y` が加算されます：
```anchorError sumEq5
unsolved goals
case cons
y : Nat
ys : List Nat
ih : NonTail.sum ys = Tail.sum ys
⊢ y + NonTail.sum ys = Tail.sumHelper y ys
```
帰納法の仮定で書き換えを行うことで、ゴールから {anchorName sumEq6}`NonTail.sum` のすべての言及が削除されます：
```anchor sumEq6
theorem non_tail_sum_eq_tail_sum : NonTail.sum = Tail.sum := by
  funext xs
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [NonTail.sum, Tail.sum, Tail.sumHelper]
    rw [ih]
```
```anchorError sumEq6
unsolved goals
case cons
y : Nat
ys : List Nat
ih : NonTail.sum ys = Tail.sum ys
⊢ y + Tail.sum ys = Tail.sumHelper y ys
```
この新しいゴールは、あるリストの和にある数を加えることは、{anchorName TailSum}`sumHelper` の最初のアキュムレータとしてその数を使うことと同じであるということを述べています。わかりやすくするために、この新しいゴールは別の定理として証明することができます：
```anchor sumEqHelperBad0
theorem helper_add_sum_accum (xs : List Nat) (n : Nat) :
    n + Tail.sum xs = Tail.sumHelper n xs := by
  skip
```
```anchorError sumEqHelperBad0
unsolved goals
xs : List Nat
n : Nat
⊢ n + Tail.sum xs = Tail.sumHelper n xs
```
繰り返しになりますが、これは帰納法による証明であり、基底ケースは {anchorTerm sumEqHelperBad1}`rfl` を使っています：
```anchor sumEqHelperBad1
theorem helper_add_sum_accum (xs : List Nat) (n : Nat) :
    n + Tail.sum xs = Tail.sumHelper n xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => skip
```
```anchorError sumEqHelperBad1
unsolved goals
case cons
n y : Nat
ys : List Nat
ih : n + Tail.sum ys = Tail.sumHelper n ys
⊢ n + Tail.sum (y :: ys) = Tail.sumHelper n (y :: ys)
```
これは帰納法のステップであるため、ゴールは帰納法の仮定 {anchorName sumEqHelperBad2}`ih` と一致するまで単純化する必要があります。{anchorName sumEqHelperBad2}`Tail.sum` と {anchorName sumEqHelperBad2}`Tail.sumHelper` の定義を使って単純化すると、以下のようになります：
```anchor sumEqHelperBad2
theorem helper_add_sum_accum (xs : List Nat) (n : Nat) :
    n + Tail.sum xs = Tail.sumHelper n xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [Tail.sum, Tail.sumHelper]
```
```anchorError sumEqHelperBad2
unsolved goals
case cons
n y : Nat
ys : List Nat
ih : n + Tail.sum ys = Tail.sumHelper n ys
⊢ n + Tail.sumHelper y ys = Tail.sumHelper (y + n) ys
```
理想的には、帰納法の仮定を使って {lit}`Tail.sumHelper (y + n) ys` を置き換えることができますが、両者は一致しません。この帰納法の仮定は {lit}`Tail.sumHelper n ys` には使えますが、{lit}`Tail.sumHelper (y + n) ys` には使えません。つまり、この証明は行き詰ってしまいます。

# 再挑戦
%%%
tag := "proving-sum-equal-again"
%%%

この方針でなんとか頑張る代わりに、ここで一歩引いて考えてみましょう。なぜこの関数の末尾再帰バージョンと非末尾再帰バージョンは等しいのでしょうか？根本的に言えばリストの各要素について、再帰版の結果に加算されるのと同じ量だけアキュムレータが増えます。この洞察によってエレガントな証明を書くことができます。重要なのは、帰納法による証明は帰納法の仮定を_任意の_アキュムレータ値に適用できるように設定しなければならないということです。

先ほどの試みは置いておいて、上記の洞察は次の文にエンコードされます：
```anchor nonTailEqHelper0
theorem non_tail_sum_eq_helper_accum (xs : List Nat) :
    (n : Nat) → n + NonTail.sum xs = Tail.sumHelper n xs := by
  skip
```
この文において、{anchorName nonTailEqHelper0}`n` がコロンの後にある型の一部であることが非常に重要です。この結果、ゴールは「全ての {lit}`n` について～」の略である {lit}`∀ (n : Nat)` で始まります。
```anchorError nonTailEqHelper0
unsolved goals
xs : List Nat
⊢ ∀ (n : Nat), n + NonTail.sum xs = Tail.sumHelper n xs
```
帰納法のタクティクを用いると、この「全ての～について～」という文を含んだゴールができます：
```anchor nonTailEqHelper1a
theorem non_tail_sum_eq_helper_accum (xs : List Nat) :
    (n : Nat) → n + NonTail.sum xs = Tail.sumHelper n xs := by
  induction xs with
  | nil => skip
  | cons y ys ih => skip
```
{anchorName nonTailEqHelper1a}`nil` のケースでは、ゴールは次のようになります：
```anchorError nonTailEqHelper1a
unsolved goals
case nil
⊢ ∀ (n : Nat), n + NonTail.sum [] = Tail.sumHelper n []
```
{anchorName nonTailEqHelper1a}`cons` の帰納法のステップでは、帰納法の仮定と具体的なゴールの両方に「全ての {lit}`n` について～」が含まれます：
```anchorError nonTailEqHelper1b
unsolved goals
case cons
y : Nat
ys : List Nat
ih : ∀ (n : Nat), n + NonTail.sum ys = Tail.sumHelper n ys
⊢ ∀ (n : Nat), n + NonTail.sum (y :: ys) = Tail.sumHelper n (y :: ys)
```
言い換えると、ゴールの証明はより難しくなりましたが、これに応じて帰納法の仮定はより有用なものになったということです。

「全ての $`x` について～」で始まる文の数学的な証明はある任意の $`x` を仮定してその文を証明します。ここで「任意」という言葉は $`x` について追加の性質を何も仮定しないことを意味し、これによって文は_どんな_ $`x` について成立します。Lean では、「全ての～について～」文は依存型の関数です：これに適用されるどんな値に対しても、この命題の根拠を返します。同様に、任意の $`x` を選ぶプロセスは {lit}`fun x => ...` を使うことと同じです。タクティク言語においては、任意の $`x` を選ぶこの処理は {kw}`intro` タクティクを使って実行されます。これは裏ではタクティクのスクリプトが完成したタイミングで関数を生成します。{kw}`intro` タクティクにはこの任意の値に使用する名前を指定します。

{anchorName nonTailEqHelper2}`nil` のケースで {kw}`intro` タクティクを使うことでゴールから {lit}`∀ (n : Nat),` が取り除かれ、仮定 {lit}`n : Nat` が追加されます：
```anchor nonTailEqHelper2
theorem non_tail_sum_eq_helper_accum (xs : List Nat) :
    (n : Nat) → n + NonTail.sum xs = Tail.sumHelper n xs := by
  induction xs with
  | nil => intro n
  | cons y ys ih => skip
```
```anchorError nonTailEqHelper2
unsolved goals
case nil
n : Nat
⊢ n + NonTail.sum [] = Tail.sumHelper n []
```
この命題の同値の両辺は、定義上 {anchorName nonTailEqHelper3}`n` に同値であるため、{anchorTerm nonTailEqHelper3}`rfl` で十分です：
```anchor nonTailEqHelper3
theorem non_tail_sum_eq_helper_accum (xs : List Nat) :
    (n : Nat) → n + NonTail.sum xs = Tail.sumHelper n xs := by
  induction xs with
  | nil =>
    intro n
    rfl
  | cons y ys ih => skip
```
{anchorName nonTailEqHelper3}`cons` のゴールにも「全ての～について～」が含まれます：
```anchorError nonTailEqHelper3
unsolved goals
case cons
y : Nat
ys : List Nat
ih : ∀ (n : Nat), n + NonTail.sum ys = Tail.sumHelper n ys
⊢ ∀ (n : Nat), n + NonTail.sum (y :: ys) = Tail.sumHelper n (y :: ys)
```
このことから {kw}`intro` を使う必要があります。
```anchor nonTailEqHelper4
theorem non_tail_sum_eq_helper_accum (xs : List Nat) :
    (n : Nat) → n + NonTail.sum xs = Tail.sumHelper n xs := by
  induction xs with
  | nil =>
    intro n
    rfl
  | cons y ys ih =>
    intro n
```
```anchorError nonTailEqHelper4
unsolved goals
case cons
y : Nat
ys : List Nat
ih : ∀ (n : Nat), n + NonTail.sum ys = Tail.sumHelper n ys
n : Nat
⊢ n + NonTail.sum (y :: ys) = Tail.sumHelper n (y :: ys)
```
これでこの証明のゴールは {anchorName nonTailEqHelper5}`NonTail.sum` と {anchorName nonTailEqHelper5}`Tail.sumHelper` の両方を {lit}`y :: ys` に適用したものとなります。単純化することで次のステップをより明確にすることができます。
```anchor nonTailEqHelper5
theorem non_tail_sum_eq_helper_accum (xs : List Nat) :
    (n : Nat) → n + NonTail.sum xs = Tail.sumHelper n xs := by
  induction xs with
  | nil =>
    intro n
    rfl
  | cons y ys ih =>
    intro n
    simp [NonTail.sum, Tail.sumHelper]
```
```anchorError nonTailEqHelper5
unsolved goals
case cons
y : Nat
ys : List Nat
ih : ∀ (n : Nat), n + NonTail.sum ys = Tail.sumHelper n ys
n : Nat
⊢ n + (y + NonTail.sum ys) = Tail.sumHelper (y + n) ys
```
このゴールは帰納法の仮定に非常に近いです。一致しない点は2つです：
 * この等式の左辺は {lit}`n + (y + NonTail.sum ys)` ですが、帰納法の仮定では左辺は {lit}`NonTail.sum ys` に何かしらの数値を足した数であることが求められています。言い換えれば、このゴールは {lit}`(n + y) + NonTail.sum ys` と書き直されるべきで、これは自然数の足し算が結合的であることから成り立ちます。
 * 左辺を {lit}`(y + n) + NonTail.sum ys` と書き換えた場合、右辺のアキュムレータの引数は {lit}`y + n` ではなく {lit}`n + y` とする必要があります。足し算は可換でもあるため、この書き換えも成り立ちます。

足し算の結合性と可換性は Lean の標準ライブラリですでに証明されています。結合性の証明は {anchorTerm NatAddAssoc}`Nat.add_assoc` という名前で {anchorTerm NatAddAssoc}`(n m k : Nat) → (n + m) + k = n + (m + k)` という型を持ち、可換性の証明は {anchorTerm NatAddComm}`Nat.add_comm` という名前で {anchorTerm NatAddComm}`(n m : Nat) → n + m = m + n` という型を持ちます。通常、{kw}`rw` タクティクには型が同値である式を指定します。しかし、引数が等式を返す依存型の関数である場合、等式がゴールの何かとマッチするようにその関数の引数を見つけようとします。ここでは結合性が適用できる可能性のある個所はただ1つですが、等式 {anchorTerm NatAddAssoc}`(n + m) + k = n + (m + k)` の右辺が証明のゴールにマッチするため、書き換えの方向は逆にしなければなりません：
```anchor nonTailEqHelper6
theorem non_tail_sum_eq_helper_accum (xs : List Nat) :
    (n : Nat) → n + NonTail.sum xs = Tail.sumHelper n xs := by
  induction xs with
  | nil =>
    intro n
    rfl
  | cons y ys ih =>
    intro n
    simp [NonTail.sum, Tail.sumHelper]
    rw [←Nat.add_assoc]
```
```anchorError nonTailEqHelper6
unsolved goals
case cons
y : Nat
ys : List Nat
ih : ∀ (n : Nat), n + NonTail.sum ys = Tail.sumHelper n ys
n : Nat
⊢ n + y + NonTail.sum ys = Tail.sumHelper (y + n) ys
```
しかし、{anchorTerm nonTailEqHelper7}`rw [Nat.add_comm]` で直接書き換えすると間違った結果になります。ここでの {kw}`rw` タクティクは間違った書き換え場所を推測しており、意図しないゴールに導きます：
```anchor nonTailEqHelper7
theorem non_tail_sum_eq_helper_accum (xs : List Nat) :
    (n : Nat) → n + NonTail.sum xs = Tail.sumHelper n xs := by
  induction xs with
  | nil =>
    intro n
    rfl
  | cons y ys ih =>
    intro n
    simp [NonTail.sum, Tail.sumHelper]
    rw [←Nat.add_assoc]
    rw [Nat.add_comm]
```
```anchorError nonTailEqHelper7
unsolved goals
case cons
y : Nat
ys : List Nat
ih : ∀ (n : Nat), n + NonTail.sum ys = Tail.sumHelper n ys
n : Nat
⊢ NonTail.sum ys + (n + y) = Tail.sumHelper (y + n) ys
```
これは {anchorName nonTailEqHelper8}`Nat.add_comm` の引数として {anchorName nonTailEqHelper8}`y` と {anchorName nonTailEqHelper8}`n` を明示的に提示することで解決します：
```anchor nonTailEqHelper8
theorem non_tail_sum_eq_helper_accum (xs : List Nat) :
    (n : Nat) → n + NonTail.sum xs = Tail.sumHelper n xs := by
  induction xs with
  | nil =>
    intro n
    rfl
  | cons y ys ih =>
    intro n
    simp [NonTail.sum, Tail.sumHelper]
    rw [←Nat.add_assoc]
    rw [Nat.add_comm y n]
```
```anchorError nonTailEqHelper8
unsolved goals
case cons
y : Nat
ys : List Nat
ih : ∀ (n : Nat), n + NonTail.sum ys = Tail.sumHelper n ys
n : Nat
⊢ n + y + NonTail.sum ys = Tail.sumHelper (n + y) ys
```
これでゴールは帰納法の仮定にマッチするようになりました。特に、帰納法の仮定の型は依存型の関数型です。{anchorName nonTailEqHelperDone}`ih` を {anchorTerm nonTailEqHelperDone}`n + y` に適用すると、期待していた型そのものになります。{kw}`exact` タクティクはその引数が正確に望みの型である場合、証明のゴールを完成させます：

```anchor nonTailEqHelperDone
theorem non_tail_sum_eq_helper_accum (xs : List Nat) :
    (n : Nat) → n + NonTail.sum xs = Tail.sumHelper n xs := by
  induction xs with
  | nil => intro n; rfl
  | cons y ys ih =>
    intro n
    simp [NonTail.sum, Tail.sumHelper]
    rw [←Nat.add_assoc]
    rw [Nat.add_comm y n]
    exact ih (n + y)
```

実際の証明では、ゴールをこのような補助的な定義の型と一致させるためにはさらにほんの少しだけ追加作業が必要になります。最初のステップは、ここでも関数の外延性を呼び出すことです：
```anchor nonTailEqReal0
theorem non_tail_sum_eq_tail_sum : NonTail.sum = Tail.sum := by
  funext xs
```
```anchorError nonTailEqReal0
unsolved goals
xs : List Nat
⊢ NonTail.sum xs = Tail.sum xs
```
次のステップは {anchorName nonTailEqReal1}`Tail.sum` を展開し、{anchorName TailSum}`Tail.sumHelper` を公開することです：
```anchor nonTailEqReal1
theorem non_tail_sum_eq_tail_sum : NonTail.sum = Tail.sum := by
  funext xs
  simp [Tail.sum]
```
```anchorError nonTailEqReal1
unsolved goals
xs : List Nat
⊢ NonTail.sum xs = Tail.sumHelper 0 xs
```
こうすることで、型はほとんど一致します。しかし、補助定理では左辺に追加で加算を行っています。言い換えると、証明のゴールは {lit}`NonTail.sum xs = Tail.sumHelper 0 xs` ですが、{anchorName nonTailEqHelper0}`non_tail_sum_eq_helper_accum` を {anchorName nonTailEqReal2}`xs` と {anchorTerm NatZeroAdd}`0` に適用すると {lit}`0 + NonTail.sum xs = Tail.sumHelper 0 xs` という型が得られます。ここで標準ライブラリには {anchorTerm NatZeroAdd}`(n : Nat) → 0 + n = n` という型を持つ {anchorTerm NatZeroAdd}`Nat.zero_add` という証明があります。この関数を {anchorTerm nonTailEqReal2}`NonTail.sum xs` に適用すると式は {anchorTerm NatZeroAddApplied}`0 + NonTail.sum xs = NonTail.sum xs` という型になり、これで右辺から左辺への書き換えによって望みの型が得られます：
```anchor nonTailEqReal2
theorem non_tail_sum_eq_tail_sum : NonTail.sum = Tail.sum := by
  funext xs
  simp [Tail.sum]
  rw [←Nat.zero_add (NonTail.sum xs)]
```
```anchorError nonTailEqReal2
unsolved goals
xs : List Nat
⊢ 0 + NonTail.sum xs = Tail.sumHelper 0 xs
```
最終的に、この補助定理によって証明が完成します：

```anchor nonTailEqRealDone
theorem non_tail_sum_eq_tail_sum : NonTail.sum = Tail.sum := by
  funext xs
  simp [Tail.sum]
  rw [←Nat.zero_add (NonTail.sum xs)]
  exact non_tail_sum_eq_helper_accum xs 0
```

この証明はアキュムレータを渡す版の末尾再帰関数が非末尾再帰版と等しいことを証明する時に使用できる一般的なパターンを示しています。最初のステップでは、開始時のアキュムレータの引数と最終結果の関係を発見することです。例えば、{anchorName TailSum}`Tail.sumHelper` を {anchorName accum_stmt}`n` のアキュムレータで開始すると、最終的な合計に {anchorName accum_stmt}`n` が加算され、{anchorName accum_stmt}`Tail.reverseHelper` を {anchorName accum_stmt}`ys` のアキュムレータで開始すると、最終的な反転されたリストが {anchorName accum_stmt}`ys` の前に追加されます。2つ目のステップは、この関係を定理として書き出し、帰納法によって証明することです。実際にはアキュムレータは常に {anchorTerm TailSum}`0` や {anchorTerm accum_stmt}`[]` などの中立な値で初期化されますが、開始時のアキュムレータを任意の値にすることができるこの一般的な文は、十分に強力な帰納法の仮定を得るために必要なものです。最後に、この補助定理を実際のアキュムレータの初期値で使用すると望ましい証明が得られます。例えば、{anchorName nonTailEqRealDone}`non_tail_sum_eq_tail_sum` ではアキュムレータは {anchorTerm TailSum}`0` が指定されます。この場合、中立的なアキュムレータの初期値が適切な場所で発生するようにゴールを書き換える必要があるかもしれません。

# 関数帰納法
%%%
tag := "fun-induction"
%%%

{anchorName nonTailEqRealDone}`non_tail_sum_eq_helper_accum` の証明は、{anchorName TailSum}`Tail.sumHelper` の実装に忠実に沿っています。しかし、実装と数学的帰納法が期待する構造は完全には一致しません。そのため、前提 {anchorName nonTailEqHelperDone}`n` を慎重に管理する必要があります。{anchorName nonTailEqHelperDone}`non_tail_sum_eq_helper_accum` の場合はわずかな作業で済みます。一方、定義が {tactic}`induction` の期待する構造からさらに離れた関数の証明では、より多くの管理作業が必要になります。

再帰関数に関する定理は、引数の1つについての帰納法で証明できます。それに加えて Lean では、関数の再帰呼び出しの構造に沿った帰納法による証明もサポートしています。この {deftech}_関数帰納法_（functional induction）を適用すると、関数の制御フローのうち再帰呼び出しを含まない分岐ごとに基底ケースが得られます。再帰呼び出しを含む分岐ごとには、帰納ステップが得られます。関数帰納法による証明では、まず再帰を含まない分岐で定理が成り立つことを示す必要があります。さらに、各再帰呼び出しの結果で定理が成り立つならば、再帰を含む分岐の結果でも定理が成り立つことを示します。

:::paragraph
関数帰納法を使うと、{anchorName nonTailEqHelperFunInd1}`non_tail_sum_eq_helper_accum` が簡潔になります：
```anchor nonTailEqHelperFunInd1
theorem non_tail_sum_eq_helper_accum (xs : List Nat) (n : Nat) :
    n + NonTail.sum xs = Tail.sumHelper n xs := by
  fun_induction Tail.sumHelper with
  | case1 n => skip
  | case2 n y ys ih => skip
```
証明の各分岐は、{anchorName TailSum}`Tail.sumHelper` の対応する分岐と一致します：
```anchorTerm TailSum
def Tail.sumHelper (soFar : Nat) : List Nat → Nat
  | [] => soFar
  | x :: xs => sumHelper (x + soFar) xs
```
最初の {anchorTerm nonTailEqHelperFunInd1}`case1` では、等式の右辺はアキュムレータの値であり、証明では {anchorName nonTailEqHelperFunInd1}`n` と呼ばれています：
```anchorError nonTailEqHelperFunInd1
unsolved goals
case case1
n : Nat
⊢ n + NonTail.sum [] = n
```
2つ目（{anchorTerm nonTailEqHelperFunInd1}`case2`）では、等式の右辺が末尾再帰ループの次のステップです：
```anchorError nonTailEqHelperFunInd1
unsolved goals
case case2
n y : Nat
ys : List Nat
ih : y + n + NonTail.sum ys = Tail.sumHelper (y + n) ys
⊢ n + NonTail.sum (y :: ys) = Tail.sumHelper (y + n) ys
```
:::

:::paragraph
得られる証明はより簡潔になります。使われる加算の性質を含め、論証の基本は同じです。しかし、管理作業は取り除かれています。アキュムレータの値を手動でやりくりする必要はもうありません。また、帰納法の仮定をインスタンス化せずにそのまま使えます：
```anchor nonTailEqHelperFunInd2
theorem non_tail_sum_eq_helper_accum (xs : List Nat) (n : Nat) :
    n + NonTail.sum xs = Tail.sumHelper n xs := by
  fun_induction Tail.sumHelper with
  | case1 n => simp [NonTail.sum]
  | case2 n y ys ih =>
    simp [NonTail.sum]
    rw [←Nat.add_assoc]
    rw [Nat.add_comm n y]
    assumption
```
:::

:::paragraph
{tactic}`grind` タクティクは、この種のゴールに非常に適しています。{tactic}`simp` や {tactic}`rw` とは異なり、方向性がありません。内部では、ゴールを完全に証明するか失敗するまで、事実のコレクションを蓄積します。また、加算の結合法則や交換法則といった算術の基本的な事実を使うように事前設定されています。さらに、帰納法の仮定などのローカルな前提も自動的に使います。{tactic}`grind` を使うと、この証明は短く要点を押さえたものになります：
```anchor nonTailEqHelperFunInd3
theorem non_tail_sum_eq_helper_accum (xs : List Nat) (n : Nat) :
    n + NonTail.sum xs = Tail.sumHelper n xs := by
  fun_induction Tail.sumHelper <;> grind [NonTail.sum]
```
この証明は、熟練したプログラマに証明を説明する方法とも一致しています：「{anchorName nonTailEqHelperFunInd3}`Tail.sumHelper` の両方の分岐を確認するだけです！」
:::

# 演習問題
%%%
tag := "tail-recursion-proof-exercises"
%%%

## 準備運動
%%%
tag := none
%%%

{anchorName NatZeroAdd}`Nat.zero_add` ・{anchorName NatAddAssoc}`Nat.add_assoc` ・{anchorName NatAddComm}`Nat.add_comm` の証明を {kw}`induction` タクティクを使って自分で書いてみましょう。

## アキュムレータについて他の証明
%%%
tag := none
%%%

### リストの反転
%%%
tag := none
%%%

{anchorName NonTailSum}`sum` についての証明を {anchorName NonTailReverse}`NonTail.reverse` と {anchorName TailReverse}`Tail.reverse` の証明に適用してください。最初のステップは {anchorName TailReverse}`Tail.reverseHelper` に渡されるアキュムレータの値と非末尾再帰的な反転の間の関係を考えることです。ちょうど {anchorName TailSum}`Tail.sumHelper` でアキュムレータに数値を追加することが全体の合計に追加することと同じように、{anchorName TailReverse}`Tail.reverseHelper` でアキュムレータに新しい要素を追加するために {anchorName names}`List.cons` を使用することは全体の結果に何らかの変更を加えることと同じです。関係性がはっきりするまで、紙と鉛筆を使って3、4例の異なるアキュムレータの値を試してください。この関係を使って適切な補助定理を証明してください。この補助定理を、リストの帰納法と_関数帰納法_（functional induction）の両方で証明してみてください。それから全体の証明を書き下してください。{anchorName reverseEqStart}`NonTail.reverse` と {anchorName TailReverse}`Tail.reverse` は多相であるため、両者が等価であることを示すには Lean が {anchorName reverseEqStart}`α` にどのような型を使うべきかを考えさせないために {lit}`@` を使う必要があります。いったん {anchorName reverseEqStart}`α` が通常の引数として扱われると、{kw}`funext` は {anchorName reverseEqStart}`α` と {anchorName reverseEqStart}`xs` の両方で呼び出されるようになります：
```anchor reverseEqStart
theorem non_tail_reverse_eq_tail_reverse :
    @NonTail.reverse = @Tail.reverse := by
  funext α xs
```
これによって適切なゴールが生まれます：
```anchorError reverseEqStart
unsolved goals
α : Type u_1
xs : List α
⊢ NonTail.reverse xs = Tail.reverse xs
```


### 階乗
%%%
tag := none
%%%


アキュムレータと結果の関係を見つけ、適切な補助定理を証明することによって、前の節の練習問題で出てきた {anchorName NonTailFact}`NonTail.factorial` が読者の末尾再帰版の解答と等しいことを証明してください。
