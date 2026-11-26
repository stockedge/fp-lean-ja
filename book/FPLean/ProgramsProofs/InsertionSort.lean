module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.ProgramsProofs.InsertionSort"

#doc (Manual) "挿入ソートと配列の更新" =>
%%%
tag := "insertion-sort-mutation"
file := "Insertion-Sort-and-Array-Mutation"
%%%

挿入ソートはソートアルゴリズムとしては最悪計算時間の複雑性において最適ではありませんが、それでもいくつもの有用な性質を持ちます：
 * 実装および理屈がシンプルで直観的であること
 * in-placeアルゴリズムであり、実行時に追加の領域を必要としないこと
 * 安定ソートである
 * 入力がソート済みである場合は高速

特にin-placeアルゴリズムである点はLeanにおいてメモリ管理の方法から有用です。いくつかのケースでは、通常では配列のコピーの操作は更新に最適化されます。これは配列内の要素の交換も含みます。

JavaScriptやJVM、.NETを含むメモリを動的に管理するほとんどの言語とランタイムでは、ガベージコレクションの追跡を用います。メモリを再要求する必要がある場合、システムはいくつかの_ルート_（コールスタックやグローバル値など）から開始し、再帰的にポインタを追いかけることで到達できる値を決定します。到達できない値はすべて割り当て解除され、メモリが解放されます。

ガベージコレクションの追跡の代替手段として、Python・Swift・Leanを含む多くの言語では参照カウントが用いられます。参照カウントを持つシステムでは、メモリ内のオブジェクトはそれへの参照がいくつあるかを追跡するフィールドを持ちます。新しい参照が確立されるとカウントが1増えます。参照が存在しなくなるとカウントが1減ります。カウントが0になると、オブジェクトは直ちに解放されます。

参照カウントには、トレーシング GC と比べて大きな欠点が1つあります。循環参照がメモリリークにつながる可能性がある点です。オブジェクト $`A` がオブジェクト $`B` を参照し、オブジェクト $`B` がオブジェクト $`A` を参照しているとします。このとき、プログラム内の他のどこからも $`A` や $`B` が参照されていなくても、両者は決して解放されません。循環参照は、制御されていない再帰、または変更可能な参照のいずれかから生じます。Lean はそのどちらもサポートしていないため、循環参照を構築することはできません。

参照カウントによってLeanのランタイムシステムのデータ構造の割り当て・解放のプリミティブが、あるオブジェクトの参照カウントが0になるかどうか、既存のオブジェクトを新しく割り当てることなく再利用するかをチェックできるようになります。これは大きな配列を扱う際には特に重要になります。


Leanの配列についての挿入ソートの実装は以下の性質を満たさなければなりません：
 1. Lean がこの関数を {kw}`partial` 注釈無しで許容するべきである
 2. 他に参照がない配列が渡された場合、新しい配列を確保するのではなく、in-placeで配列を変更すること

最初の性質は簡単にチェックできます：もしLeanがその定義を受け入れるならば満足します。しかし2つ目は検証方法が必要になります。Leanには下記のシグネチャを持つ {anchorName dbgTraceIfSharedSig}`dbgTraceIfShared` という関数が組み込まれています：
```anchor dbgTraceIfSharedSig
#check dbgTraceIfShared
```
```anchorInfo dbgTraceIfSharedSig
dbgTraceIfShared.{u} {α : Type u} (s : String) (a : α) : α
```
これは引数として文字列と値を受け取り、もしその値に複数の参照があれば渡された文字列を使用したメッセージを標準エラーに出力し、値を返します。これは厳密には純粋関数ではありません。しかし、これは関数が実際にメモリを割り当てたりコピーしたりせずにメモリを再利用できるかどうかをチェックするために、開発中にのみ使用することを意図しています。

{anchorName dbgTraceIfSharedSig}`dbgTraceIfShared` の使い方を学ぶにあたって、{kw}`#eval` がコンパイルされたコード中のものよりも多くの値が共有されていると報告することを知ることが大事です。これは混乱を招く恐れがあります。エディタで実験するよりも、{lit}`lake` を使って実行可能ファイルをビルドすることが重要です。

挿入ソートは2つのループから構成されます。外側のループはポインタをソート対象の配列中で左から右に動かします。各繰り返しの後に、配列内のポインタの左側はソートされる一方で右側は未ソートとなります。内側のループはポインタが指す要素を受け取り、それを適切な場所が見つかりループの不変条件が復元するまで左へと移動させます。言い換えると、各繰り返しは配列の次の要素をソート済み領域の適切な位置に挿入します。

# 内側のループ
%%%
tag := "inner-insertion-sort-loop"
%%%

挿入ソートの内側のループは配列と挿入する要素を引数として受け取る末尾再帰関数として実装することができます。挿入されるこの要素は、左側の要素の方が小さいときか配列の先頭にたどり着くまで繰り返し左の要素と入れ替えられ続けます。内側のループは配列のインデックスとして使われる {anchorName insertSorted}`Fin` の中の {anchorName insertionSortLoop}`Nat` に対して構造的に再帰的です：

```anchor insertSorted
def insertSorted [Ord α] (arr : Array α) (i : Fin arr.size) : Array α :=
  match i with
  | ⟨0, _⟩ => arr
  | ⟨i' + 1, _⟩ =>
    match Ord.compare arr[i'] arr[i] with
    | .lt | .eq => arr
    | .gt =>
      insertSorted (arr.swap i' i) ⟨i', by grind⟩
```
インデックス {anchorName insertSorted}`i` が {anchorTerm insertSorted}`0` ならば、ソート済み領域に挿入されるこの要素はすでに領域の先頭であり最小の値です。インデックスが {anchorTerm insertSorted}`i' + 1` ならば、{anchorName insertSorted}`i'` 番目の要素は {anchorName insertSorted}`i` 番目の要素と比較されるべきです。ここで {anchorName insertSorted}`i` は {anchorTerm insertSorted}`Fin arr.size` 型ですが、{anchorName insertSorted}`i'` は {anchorName insertSorted}`i` の {anchorName names}`val` フィールドから得られたものなのでただの {anchorName insertionSortLoop}`Nat` であることに注意してください。それでも、配列のインデックス記法をチェックする証明の自動化には、線形整数算術のソルバが含まれています。そのため、{anchorName insertSorted}`i'` は自動的にインデックスとして使えます。

これら2つの要素を調べて比較します。左の要素が挿入される要素以下であれば、ループは終了し、ループ不変条件が復元されます。もし左の要素が挿入される要素より大きければ、要素が入れ替わり内側のループが再び始まります。{anchorName names}`Array.swap` は両方のインデックスを {anchorName names}`Nat` として受け取り、裏では配列のインデックス付けと同じタクティクを使って、それらが範囲内にあることを保証します。

それでも、再帰呼び出しに使う {anchorName names}`Fin` には、2つの要素を入れ替えた結果で {anchorName insertSorted}`i'` が範囲内にあるという証明が必要です。{anchorTerm insertSorted}`grind` タクティクのデータベースには、配列の2つの要素を入れ替えてもサイズは変わらないという事実が含まれています。これと、元の配列で {anchorTerm insertSorted}`i' + 1` が範囲内にあるという事実を組み合わせると、{anchorTerm insertSorted}`grind` は入れ替え後も {anchorName insertSorted}`i'` が範囲内にあると結論づけられます。


# 外側のループ
%%%
tag := "outer-insertion-sort-loop"
%%%

挿入ソートの外側のループでは、ポインタを左から右へ動かし、各繰り返しで {anchorName insertionSortLoop}`insertSorted` を呼び出してポインタの要素を配列の正しい位置に挿入します。このループの基本形は {anchorTerm etc}`Array.map` の実装に似ています：
```anchor insertionSortLoopTermination
def insertionSortLoop [Ord α] (arr : Array α) (i : Nat) : Array α :=
  if h : i < arr.size then
    insertionSortLoop (insertSorted arr ⟨i, h⟩) (i + 1)
  else
    arr
```
エラーが発生します。というのも再帰呼び出しのたびに減少する引数がないからです：
```anchorError insertionSortLoopTermination
fail to show termination for
  insertionSortLoop
with errors
failed to infer structural recursion:
Not considering parameter α of insertionSortLoop:
  it is unchanged in the recursive calls
Not considering parameter #2 of insertionSortLoop:
  it is unchanged in the recursive calls
Cannot use parameter arr:
  the type Array α does not have a `.brecOn` recursor
Cannot use parameter i:
  failed to eliminate recursive application
    insertionSortLoop (insertSorted arr ⟨i, h⟩) (i + 1)


Could not find a decreasing measure.
The basic measures relate at each recursive call as follows:
(<, ≤, =: relation proved, ? all proofs failed, _: no proof attempted)
            arr i #1
1) 569:4-55   ? ?  ?

#1: arr.size - i

Please use `termination_by` to specify a decreasing measure.
```
Lean を使うと、反復ごとに定数の上限に向かって増加する {anchorName insertionSortLoop}`Nat` が停止する関数につながることを証明できます。しかし、この関数では反復ごとに配列が {anchorName insertionSortLoop}`insertSorted` を呼び出した結果に置き換えられるため、定数の上限がありません。

停止についての証明を構築する前に、{kw}`partial` 修飾子を使って定義をテストし、これが期待される答えを返すことを確認しておくと便利です：

```anchor partialInsertionSortLoop
partial def insertionSortLoop [Ord α] (arr : Array α) (i : Nat) : Array α :=
  if h : i < arr.size then
    insertionSortLoop (insertSorted arr ⟨i, h⟩) (i + 1)
  else
    arr
```
```anchor insertionSortPartialOne
#eval insertionSortLoop #[5, 17, 3, 8] 0
```
```anchorInfo insertionSortPartialOne
#[3, 5, 8, 17]
```
```anchor insertionSortPartialTwo
#eval insertionSortLoop #["metamorphic", "igneous", "sedimentary"] 0
```
```anchorInfo insertionSortPartialTwo
#["igneous", "metamorphic", "sedimentary"]
```

## 停止性
%%%
tag := "insertionSortLoop-termination"
%%%

ここでもまた、インデックスと配列のサイズの差が各再帰呼び出しのたびに小さくなっていくため関数は停止します。しかし、今回Leanはこの {kw}`termination_by` を受理しません：
```anchor insertionSortLoopProof1
def insertionSortLoop [Ord α] (arr : Array α) (i : Nat) : Array α :=
  if h : i < arr.size then
    insertionSortLoop (insertSorted arr ⟨i, h⟩) (i + 1)
  else
    arr
termination_by arr.size - i
```
```anchorError insertionSortLoopProof1
failed to prove termination, possible solutions:
  - Use `have`-expressions to prove the remaining goals
  - Use `termination_by` to specify a different well-founded relation
  - Use `decreasing_by` to specify your own tactic for discharging this kind of goal
α : Type u_1
inst✝ : Ord α
arr : Array α
i : Nat
h : i < arr.size
⊢ (insertSorted arr ⟨i, h⟩).size - (i + 1) < arr.size - i
```
問題はLeanが {anchorName insertionSortLoop}`insertSorted` が渡された配列と同じサイズの配列を返すことを知る方法がないことです。{anchorName insertionSortLoop}`insertionSortLoop` が停止することを証明するには、まず {anchorName insertionSortLoop}`insertSorted` が配列のサイズを変更しないことを証明する必要があります。エラーメッセージから証明されていない停止条件を関数にコピーし、{anchorTerm insertionSortLoopSorry}`sorry` で「証明」することで、この関数を一時的に受け入れることができます：
```anchor insertionSortLoopSorry
def insertionSortLoop [Ord α] (arr : Array α) (i : Nat) : Array α :=
  if h : i < arr.size then
    have : (insertSorted arr ⟨i, h⟩).size - (i + 1) < arr.size - i := by
      sorry
    insertionSortLoop (insertSorted arr ⟨i, h⟩) (i + 1)
  else
    arr
termination_by arr.size - i
```
```anchorWarning insertionSortLoopSorry
declaration uses `sorry`
```

{anchorName insertionSortLoop}`insertSorted` は挿入される要素のインデックスに対して構造的に再帰的であるため、証明はインデックスに対する帰納法で行う必要があります。基底ケースでは配列は変更されずに返されるので、その長さは確かに変化しません。帰納法のステップでは、次の小さいインデックスで再帰的に呼び出しても配列の長さは変わらないという帰納法の仮定が成り立ちます。ここでは2つのケースを考慮します：要素がソート済みの領域に完全に挿入され、配列が変更されずに返される場合と、再帰呼び出しの前に要素が次の要素と交換される場合です。しかし、配列の2つの要素を入れ替えてもサイズは変わらないため、帰納法の仮定によれば次のインデックスによる再帰呼び出しは、引数と同じサイズの配列を返します。したがってサイズは変わりません。

この自然言語の定理文をLeanに翻訳し、本章のテクニックを使って進めば、基底ケースの証明と帰納法のステップを進めるには十分です：
```anchor insert_sorted_size_eq_0
theorem insert_sorted_size_eq [Ord α] (arr : Array α) (i : Fin arr.size) :
    (insertSorted arr i).size = arr.size := by
  match i with
  | ⟨j, isLt⟩ =>
    induction j with
    | zero => simp [insertSorted]
    | succ j' ih =>
      simp [insertSorted]
```
帰納法のステップ中で {anchorName insert_sorted_size_eq_0}`insertSorted` を使って単純化することで {anchorName insert_sorted_size_eq_0}`insertSorted` 内のパターンマッチが現れます：
```anchorError insert_sorted_size_eq_0
unsolved goals
case succ
α : Type u_1
inst✝ : Ord α
arr : Array α
i : Fin arr.size
j' : Nat
ih : ∀ (isLt : j' < arr.size), (insertSorted arr ⟨j', isLt⟩).size = arr.size
isLt : j' + 1 < arr.size
⊢ (match compare arr[j'] arr[j' + 1] with
    | Ordering.lt => arr
    | Ordering.eq => arr
    | Ordering.gt => insertSorted (arr.swap j' (j' + 1) ⋯ ⋯) ⟨j', ⋯⟩).size =
  arr.size
```
{kw}`if` や {kw}`match` を含むゴールに直面した時、{anchorTerm insert_sorted_size_eq_1}`split` タクティク（マージソートの定義で使われている {anchorName splitList (module := Examples.ProgramsProofs.Inequalities)}`splitList` 関数と混同しないように）は制御フローのパスごとにゴールを新しいゴールに置き換えます：
```anchor insert_sorted_size_eq_1
theorem insert_sorted_size_eq [Ord α] (arr : Array α) (i : Fin arr.size) :
    (insertSorted arr i).size = arr.size := by
  match i with
  | ⟨j, isLt⟩ =>
    induction j with
    | zero => simp [insertSorted]
    | succ j' ih =>
      simp [insertSorted]
      split
```
通常、文が_どのように_証明されたかは問題にならず、_証明されたこと_だけが重要です。そのため、Lean の出力では、証明は通常 {lit}`⋯` に置き換えられます。また、新しいゴールにはそれぞれ、どの分岐からそのゴールに至ったかを示す前提があり、この場合は {lit}`heq✝` という名前が付いています：
```anchorError insert_sorted_size_eq_1
unsolved goals
case h_1
α : Type u_1
inst✝ : Ord α
arr : Array α
i : Fin arr.size
j' : Nat
ih : ∀ (isLt : j' < arr.size), (insertSorted arr ⟨j', isLt⟩).size = arr.size
isLt : j' + 1 < arr.size
x✝ : Ordering
heq✝ : compare arr[j'] arr[j' + 1] = Ordering.lt
⊢ arr.size = arr.size

case h_2
α : Type u_1
inst✝ : Ord α
arr : Array α
i : Fin arr.size
j' : Nat
ih : ∀ (isLt : j' < arr.size), (insertSorted arr ⟨j', isLt⟩).size = arr.size
isLt : j' + 1 < arr.size
x✝ : Ordering
heq✝ : compare arr[j'] arr[j' + 1] = Ordering.eq
⊢ arr.size = arr.size

case h_3
α : Type u_1
inst✝ : Ord α
arr : Array α
i : Fin arr.size
j' : Nat
ih : ∀ (isLt : j' < arr.size), (insertSorted arr ⟨j', isLt⟩).size = arr.size
isLt : j' + 1 < arr.size
x✝ : Ordering
heq✝ : compare arr[j'] arr[j' + 1] = Ordering.gt
⊢ (insertSorted (arr.swap j' (j' + 1) ⋯ ⋯) ⟨j', ⋯⟩).size = arr.size
```
両方のケースに対して単純な証明を書くよりも、{anchorTerm insert_sorted_size_eq_2}`split` の後に {anchorTerm insert_sorted_size_eq_2}`<;> try rfl` を加えることで2つの単純なケースはたちまち消え、1つのゴールだけが残ります：
```anchor insert_sorted_size_eq_2
theorem insert_sorted_size_eq [Ord α] (arr : Array α) (i : Fin arr.size) :
    (insertSorted arr i).size = arr.size := by
  match i with
  | ⟨j, isLt⟩ =>
    induction j with
    | zero => simp [insertSorted]
    | succ j' ih =>
      simp [insertSorted]
      split <;> try rfl
```
```anchorError insert_sorted_size_eq_2
unsolved goals
case h_3
α : Type u_1
inst✝ : Ord α
arr : Array α
i : Fin arr.size
j' : Nat
ih : ∀ (isLt : j' < arr.size), (insertSorted arr ⟨j', isLt⟩).size = arr.size
isLt : j' + 1 < arr.size
x✝ : Ordering
heq✝ : compare arr[j'] arr[j' + 1] = Ordering.gt
⊢ (insertSorted (arr.swap j' (j' + 1) ⋯ ⋯) ⟨j', ⋯⟩).size = arr.size
```

残念なことに、帰納法の仮定はこのゴールを証明するには不十分です。帰納法の仮定は {anchorName insert_sorted_size_eq_3}`arr` に対して {anchorName insert_sorted_size_eq_3}`insertSorted` を呼び出すとサイズが変わらないことを述べていますが、証明のゴールは再帰的な呼び出しの結果と置換の結果がサイズを変えないことを示すことです。証明を成功させるには、小さい方のインデックスを引数として {anchorName insert_sorted_size_eq_3}`insertSorted` に渡す_任意の_配列に対して機能する帰納法の仮定が必要です。

{anchorTerm insert_sorted_size_eq_3}`induction` タクティクに {anchorTerm insert_sorted_size_eq_3}`generalizing` オプションを使用することで強力な帰納法の仮定を得ることができます。このオプションは、基底ケース、帰納法の仮定、および帰納法のステップで示されるゴールを生成するために使用される文にコンテキストから追加の仮定をもたらします。{anchorName insert_sorted_size_eq_3}`arr` を一般化することで、より強力な仮定を導くことができます：
```anchor insert_sorted_size_eq_3
theorem insert_sorted_size_eq [Ord α] (arr : Array α) (i : Fin arr.size) :
    (insertSorted arr i).size = arr.size := by
  match i with
  | ⟨j, isLt⟩ =>
    induction j generalizing arr with
    | zero => simp [insertSorted]
    | succ j' ih =>
      simp [insertSorted]
      split <;> try rfl
```
その結果、{anchorName insert_sorted_size_eq_3}`arr` は帰納法の仮定の「全ての～について～」文の一部となります：
```anchorError insert_sorted_size_eq_3
unsolved goals
case h_3
α : Type u_1
inst✝ : Ord α
j' : Nat
ih : ∀ (arr : Array α) (i : Fin arr.size) (isLt : j' < arr.size), (insertSorted arr ⟨j', isLt⟩).size = arr.size
arr : Array α
i : Fin arr.size
isLt : j' + 1 < arr.size
x✝ : Ordering
heq✝ : compare arr[j'] arr[j' + 1] = Ordering.gt
⊢ (insertSorted (arr.swap j' (j' + 1) ⋯ ⋯) ⟨j', ⋯⟩).size = arr.size
```

:::paragraph
しかし、この証明全体は手に負えなくなっていきます。次のステップは置換結果の長さを表す変数を導入し、それが {anchorTerm insert_sorted_size_eq_3}`arr.size` と等しいことを示し、この変数が再帰呼び出しの結果得られる配列の長さとも等しいことを示すことです。これらの等式を連鎖させて、ゴールを証明することができます。しかし、_関数帰納法_（functional induction）を使う方がはるかに簡単です：
```anchor insert_sorted_size_eq_funInd1
theorem insert_sorted_size_eq [Ord α]
    (arr : Array α) (i : Fin arr.size) :
    (insertSorted arr i).size = arr.size := by
  fun_induction insertSorted with
  | case1 arr => skip
  | case2 arr i this isLt => skip
  | case3 arr i this isEq => skip
  | case4 arr i this isGt ih => skip
```
最初のゴールは、インデックス {anchorTerm insertSorted}`0` のケースです。ここでは配列が変更されないため、サイズが変わらないことを証明するのに複雑な手順は必要ありません：
```anchorError insert_sorted_size_eq_funInd1
unsolved goals
case case1
α : Type u_1
inst✝ : Ord α
arr✝ arr : Array α
isLt✝ : 0 < arr.size
⊢ arr.size = arr.size
```
次の2つのゴールは同じで、要素比較の {anchorName insertSorted}`.lt` と {anchorName insertSorted}`.eq` のケースに対応します。ローカルな前提 {anchorName insert_sorted_size_eq_funInd1}`isLt` と {anchorName insert_sorted_size_eq_funInd1}`isEq` を使うと、{anchorTerm insertSorted}`match` の正しい分岐を選択できます：
```anchorError insert_sorted_size_eq_funInd1
unsolved goals
case case2
α : Type u_1
inst✝ : Ord α
arr✝ arr : Array α
i : Nat
this : i + 1 < arr.size
isLt : compare arr[i] arr[⟨i.succ, this⟩] = Ordering.lt
⊢ (match compare arr[i] arr[⟨i.succ, this⟩] with
    | Ordering.lt => arr
    | Ordering.eq => arr
    | Ordering.gt => insertSorted (arr.swap i ↑⟨i.succ, this⟩ ⋯ ⋯) ⟨i, ⋯⟩).size =
  arr.size
```
```anchorError insert_sorted_size_eq_funInd1
unsolved goals
case case3
α : Type u_1
inst✝ : Ord α
arr✝ arr : Array α
i : Nat
this : i + 1 < arr.size
isEq : compare arr[i] arr[⟨i.succ, this⟩] = Ordering.eq
⊢ (match compare arr[i] arr[⟨i.succ, this⟩] with
    | Ordering.lt => arr
    | Ordering.eq => arr
    | Ordering.gt => insertSorted (arr.swap i ↑⟨i.succ, this⟩ ⋯ ⋯) ⟨i, ⋯⟩).size =
  arr.size
```
最後のケースでは、{anchorTerm insertSorted}`match` が簡約されたあと、挿入の次のステップで配列のサイズが保たれることを証明する作業が残ります。具体的には、帰納法の仮定では、次のステップのサイズは入れ替えた結果のサイズと等しくなります。しかし、求めたい結論は、元の配列のサイズと等しいことです：
```anchorError insert_sorted_size_eq_funInd1
unsolved goals
case case4
α : Type u_1
inst✝ : Ord α
arr✝ arr : Array α
i : Nat
this : i + 1 < arr.size
isGt : compare arr[i] arr[⟨i.succ, this⟩] = Ordering.gt
ih : (insertSorted (arr.swap i ↑⟨i.succ, this⟩ ⋯ ⋯) ⟨i, ⋯⟩).size = (arr.swap i ↑⟨i.succ, this⟩ ⋯ ⋯).size
⊢ (match compare arr[i] arr[⟨i.succ, this⟩] with
    | Ordering.lt => arr
    | Ordering.eq => arr
    | Ordering.gt => insertSorted (arr.swap i ↑⟨i.succ, this⟩ ⋯ ⋯) ⟨i, ⋯⟩).size =
  arr.size
```
:::

:::paragraph
{tactic}`grind` タクティクを使うと、4つのケースすべてを処理できます：
```anchor insert_sorted_size_eq_funInd
theorem insert_sorted_size_eq [Ord α]
    (arr : Array α) (i : Fin arr.size) :
    (insertSorted arr i).size = arr.size := by
  fun_induction insertSorted <;> grind
```
:::

:::paragraph
これでこの証明を使って {anchorName insertionSortLoopSorry}`insertionSortLoop` の {anchorTerm insertionSortLoopSorry}`sorry` を置き換えることができます。特に、この定理を使うと {anchorTerm insertionSortLoop}`grind` が成功します：
```anchor insertionSortLoop
def insertionSortLoop [Ord α] (arr : Array α) (i : Nat) : Array α :=
  if h : i < arr.size then
    have : (insertSorted arr ⟨i, h⟩).size - (i + 1) < arr.size - i := by
      grind [insert_sorted_size_eq]
    insertionSortLoop (insertSorted arr ⟨i, h⟩) (i + 1)
  else
    arr
termination_by arr.size - i
```
:::


# ドライバ関数
%%%
tag := "insertion-sort-driver-function"
%%%

挿入ソート自体は {anchorName insertionSort}`insertionSortLoop` を呼び出し、配列のソート済み領域と未ソート領域を区切るインデックスを {anchorTerm insertionSort}`0` に初期化します：

```anchor insertionSort
def insertionSort [Ord α] (arr : Array α) : Array α :=
   insertionSortLoop arr 0
```

簡単なテストをいくつかやってみると、この関数は少なくともあからさまに間違ってはいません：
```anchor insertionSortNums
#eval insertionSort #[3, 1, 7, 4]
```
```anchorInfo insertionSortNums
#[1, 3, 4, 7]
```
```anchor insertionSortStrings
#eval insertionSort #[ "quartz", "marble", "granite", "hematite"]
```
```anchorInfo insertionSortStrings
#["granite", "hematite", "marble", "quartz"]
```

# これは本当に挿入ソート？
%%%
tag := "insertion-sort-in-place"
%%%


挿入ソートはin-placeのソートアルゴリズムとして_定義されています_。最悪実行時間が2倍になるにも関わらず挿入ソートが有用であるのは、余分な領域を割り当てず、ほぼソート済みのデータを効率的に扱う安定したソートアルゴリズムであるからです。もし内部ループの各繰り返しが新しい配列を割り当てるのであれば、このアルゴリズムは_本物の_挿入ソートではありません。

{anchorName names}`Array.set` や {anchorName names}`Array.swap` などのLeanの配列操作は対象の配列の参照カウントが1より大きいかどうかをチェックします。もし大きければ、その配列はコードの複数の個所から見えることになり、コピーしなければならないことになります。そうでなければLeanはもはや純粋関数型言語ではなくなってしまいます。しかし、参照カウントがちょうど1の場合、その値に対する潜在的な観測者はほかに存在しません。このような場合、配列のプリミティブはその場で配列を変更します。ここ以外のプログラムが知り得ないことはそれ等自身を傷つけることはありません。

Leanの証明論理は純粋関数型プログラムのレベルで機能するのであって、その下にある実装に対しては機能しません。つまりプログラムが不必要にデータをコピーしているかどうかを発見する最善の方法は、それをテストすることです。更新が必要な各ポイントで {anchorName dbgTraceIfSharedSig}`dbgTraceIfShared` の呼び出しを追加すると、問題の値が複数の参照を持つ場合に提供されたメッセージが {lit}`stderr` に出力されます。

挿入ソートは変更ではなくコピーをしてしまう恐れのある箇所がまさに一か所あります：{anchorName names}`Array.swap` の呼び出しです。{anchorTerm insertSorted}`arr.swap i' i` を {anchorTerm InstrumentedInsertionSort (module := Examples.ProgramsProofs.InstrumentedInsertionSort)}`(dbgTraceIfShared "array to swap" arr).swap i' i` に置き換えることで、プログラムはプログラムを変更できない時は必ず {lit}`shared RC array to swap` を出力するようになります。しかし、追加の関数呼び出しが加わることの変化によって証明も変わってしまいます。{anchorName dbgTraceIfSharedSig}`dbgTraceIfShared` が引数の長さを保つという局所的な前提を追加し、いくつかの {anchorTerm InstrumentedInsertionSort (module:=Examples.ProgramsProofs.InstrumentedInsertionSort)}`grind` の呼び出しに追加するだけでプログラムと証明は修正されます。

挿入ソートの計装用の完全なコードは以下の通りです：
```anchor InstrumentedInsertionSort (module := Examples.ProgramsProofs.InstrumentedInsertionSort)
def insertSorted [Ord α] (arr : Array α) (i : Fin arr.size) : Array α :=
  match i with
  | ⟨0, _⟩ => arr
  | ⟨i' + 1, _⟩ =>
    have : i' < arr.size := by
      grind
    match Ord.compare arr[i'] arr[i] with
    | .lt | .eq => arr
    | .gt =>
      have : (dbgTraceIfShared "array to swap" arr).size = arr.size := by
        grind [dbgTraceIfShared]
      insertSorted
        ((dbgTraceIfShared "array to swap" arr).swap i' i)
        ⟨i', by grind [dbgTraceIfShared]⟩

theorem insert_sorted_size_eq [Ord α]
    (arr : Array α) (i : Fin arr.size) :
    (insertSorted arr i).size = arr.size := by
  fun_induction insertSorted <;> grind [dbgTraceIfShared]

def insertionSortLoop [Ord α] (arr : Array α) (i : Nat) : Array α :=
  if h : i < arr.size then
    have : (insertSorted arr ⟨i, h⟩).size - (i + 1) < arr.size - i := by
      grind [insert_sorted_size_eq]
    insertionSortLoop (insertSorted arr ⟨i, h⟩) (i + 1)
  else
    arr
termination_by arr.size - i

def insertionSort [Ord α] (arr : Array α) : Array α :=
  insertionSortLoop arr 0
```

計装が実際に機能するかどうかをチェックするにはちょっとした工夫が必要です。まずLeanのコンパイラはコンパイル時にすべての引数が分かっている場合、関数呼び出しを積極的に最適化します。そのため計装のために大きな配列に {anchorName InstrumentedInsertionSort (module:=Examples.ProgramsProofs.InstrumentedInsertionSort)}`insertionSort` を適用するプログラムを書くだけでは不十分です。というのもコンパイル結果のコードはソート済みの配列だけが定数として含まれる可能性があるからです。コンパイラがソートルーチンを最適化しないようにする最も簡単な方法は {anchorName getLines (module:=Examples.ProgramsProofs.InstrumentedInsertionSort)}`stdin` から配列を読み込むことです。次に、コンパイラはデッドコードの除去を行います。もし {kw}`let` に束縛された変数が使われることがなければ、プログラムへの余分な {kw}`let` を追加しても実行中のコードの参照が増えるとは限りません。余分な参照が完全に除去されないようにするためには、余分な参照が何らかの形で使われるようにすることが重要です。

計装をテストする最初のステップは標準入力から行の配列を読み込む {anchorName getLines (module := Examples.ProgramsProofs.InstrumentedInsertionSort)}`getLines` を書くことです：
```anchor getLines (module := Examples.ProgramsProofs.InstrumentedInsertionSort)
def getLines : IO (Array String) := do
  let stdin ← IO.getStdin
  let mut lines : Array String := #[]
  let mut currLine ← stdin.getLine
  while !currLine.isEmpty do
     -- Drop trailing newline:
    lines := lines.push (currLine.dropEnd 1).copy
    currLine ← stdin.getLine
  pure lines
```
{anchorName various (module:=Examples.ProgramsProofs.InstrumentedInsertionSort)}`IO.FS.Stream.getLine` は末尾の開業を含む完全なテキスト行を返します。ファイル終端記号に到達した場合は {anchorTerm mains (module:=Examples.ProgramsProofs.InstrumentedInsertionSort)}`""` を返します。

次に、2つの別々の {anchorName main (module:=Examples.ProgramsProofs.InstrumentedInsertionSort)}`main` ルーチンが必要です。どちらも標準入力からソート対象の配列を読み込み、これによってコンパイル時に {anchorName mains (module:=Examples.ProgramsProofs.InstrumentedInsertionSort)}`insertionSort` の呼び出しが戻り値に置き換えられないようにします。どちらもコンソールに出力し、これにより {anchorName insertionSort}`insertionSort` の呼び出しが完全に最適化されることはありません。一方はソートされた配列のみを表示し、もう一方はソートされた配列と元の配列を両方表示します。2番目の関数は {anchorName names}`Array.swap` が新しい配列を確保しなければならなかったという警告を表示します：
```anchor mains (module := Examples.ProgramsProofs.InstrumentedInsertionSort)
def mainUnique : IO Unit := do
  let lines ← getLines
  for line in insertionSort lines do
    IO.println line

def mainShared : IO Unit := do
  let lines ← getLines
  IO.println "--- Sorted lines: ---"
  for line in insertionSort lines do
    IO.println line

  IO.println ""
  IO.println "--- Original data: ---"
  for line in lines do
    IO.println line
```

実際の {anchorName main (module:=Examples.ProgramsProofs.InstrumentedInsertionSort)}`main` は与えらえたコマンドライン引数に基づいて2つのメインアクションのうち1つを選択するだけです：
```anchor main (module := Examples.ProgramsProofs.InstrumentedInsertionSort)
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--shared"] => mainShared; pure 0
  | ["--unique"] => mainUnique; pure 0
  | _ =>
    IO.println "Expected either \"--shared\" or \"--unique\""
    pure 1
```

引数無しで実行すると、期待通りの使用情報が得られます：
```interaction «sort-sharing» "sort-demo"
{ command := "sort",
  script := #[
    .expect "Expected either \"--shared\" or \"--unique\"",
    .exitCode 1] }
---
$ sort
< Expected either "--shared" or "--unique"
```

ファイル {lit}`test-data` は以下の岩についての情報を保持します：
```file «sort-sharing» "sort-demo/test-data"
schist
feldspar
diorite
pumice
obsidian
shale
gneiss
marble
flint
```

これらの岩石に計装用の挿入ソートを使うとアルファベット順に印字されます：
```commands «sort-sharing» "sort-demo"
$ sort --unique < test-data
diorite
feldspar
flint
gneiss
marble
obsidian
pumice
schist
shale
```

しかし、元の配列への参照が保持されるバージョンでは、最初に {anchorName names}`Array.swap` を呼び出した時から {lit}`stderr` （つまり {lit}`shared RC array to swap` ）に通知が行われます：
```commands «sort-sharing» "sort-demo"
$ sort --shared < test-data
--- Sorted lines: ---
diorite
feldspar
flint
gneiss
marble
obsidian
pumice
schist
shale

--- Original data: ---
schist
feldspar
diorite
pumice
obsidian
shale
gneiss
marble
flint
shared RC array to swap
```
{lit}`shared RC` が1つしか表示されないということは、配列が1度だけコピーされることを意味します。これは、{anchorName names}`Array.swap` を呼び出した結果のコピー自体が一意であるためであり、それ以上コピーする必要はありません。命令型言語では、配列を参照渡しする前に明示的にコピーすることを忘れると微妙なバグが発生することがあります。{lit}`sort --shared` を実行すると、Leanのプログラムの純粋関数的な意味を保つために必要な分だけ配列がコピーされますが、それ以上はコピーされません。


# その他の更新の機会
%%%
tag := none
%%%

参照が一意である場合にコピーの代わりに更新を使用するのは配列更新演算子に限ったことではありません。Lean は参照カウントが0になりそうなコンストラクタを「リサイクル」し、新しいデータを割り当てる代わりに再利用しようとします。これは例えば、{anchorName names}`List.map` が連結リストをその場で更新することを意味します。Lean のコードでホット・ループを最適化する最も重要なステップの1つは、変更されるデータが複数の場所から参照されないようにすることです。

# 演習問題
%%%
tag := "insertion-sort-exercises"
%%%


 * 配列を反転させる関数を書いてください。入力配列の参照カウントが1の場合、関数が新しい配列を確保しないことをテストしてください。

 * 配列に対してマージソートかクイックソートのどちらかを実装してください。読者の実装が停止することを証明し、期待以上の配列を確保しないことをテストしてください。これは難しい練習問題です！
