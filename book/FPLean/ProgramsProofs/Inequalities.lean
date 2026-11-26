module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.ProgramsProofs.Inequalities"

#doc (Manual) "その他の不等式" =>
%%%
tag := "more-inequalities"
file := "More-Inequalities"
%%%

{anchorName ArrayMapHelperOk (module:=Examples.ProgramsProofs.Arrays)}`arrayMapHelper` と {anchorName ArrayFindHelper (module:=Examples.ProgramsProofs.Arrays)}`findHelper` が停止することをチェックするにはLeanの組み込みの証明自動化だけで十分です。必要なものは再帰的に呼び出すたびに値が減少する式を提供することだけです。しかし、Leanの組み込みの自動化は魔法ではないため、しばしば手助けが必要になります。

# マージソート
%%%
tag := "merge-sort"
%%%


停止証明が自明でない関数の一例として、{moduleName}`List` のマージソートがあります。マージソートは2つのフェーズから構成されます。まずリストが半分に分割されます。半分になったそれぞれがマージソートでソートされ、その結果を結合してより大きなソート済みリストにする関数を使ってマージされます。基本ケースは空リストと要素が1つのリストで、どちらもすでにソート済みであると見なされます。

2つのソート済みのリストをマージするには2つの基本ケースを考慮する必要があります：
 1. どちらかのリストが空であれば、結果はもう片方のリストになります。
 2. どちらのリストも空でない場合、それらの先頭を比較します。この関数の結果は2つのリストのどちらか小さい方の先頭に両方のリストの残りの要素をマージした結果が続きます。

これはどちらのリストに対しても構造的に再帰的ではありません。再帰呼び出しのたびに2つのリストのどちらかから1つの要素が削除されるため再帰は終了します。内部では、Lean はこの事実を使って再帰が停止することを証明します：

```anchor merge
def merge [Ord α] (xs : List α) (ys : List α) : List α :=
  match xs, ys with
  | [], _ => ys
  | _, [] => xs
  | x'::xs', y'::ys' =>
    match Ord.compare x' y' with
    | .lt | .eq => x' :: merge xs' (y' :: ys')
    | .gt => y' :: merge (x'::xs') ys'
```


リストを分割する簡単な方法は、入力リストの各要素を2つの出力リストに楮に追加することです：

```anchor splitList
def splitList (lst : List α) : (List α × List α) :=
  match lst with
  | [] => ([], [])
  | x :: xs =>
    let (a, b) := splitList xs
    (x :: b, a)
```
この分割関数は構造的再帰です。

マージソートでは基本ケースに到達したかどうかをチェックします。もしそうであれば入力リストを返します。そうでない場合は、入力を分割し、それぞれの半分をソートした結果をマージします：
```anchor mergeSortNoTerm
def mergeSort [Ord α] (xs : List α) : List α :=
  if h : xs.length < 2 then
    match xs with
    | [] => []
    | [x] => [x]
  else
    let halves := splitList xs
    merge (mergeSort halves.fst) (mergeSort halves.snd)
```
Lean のパターンマッチのコンパイラは {anchorTerm mergeSortNoTerm}`xs.length < 2` かどうかをテストする {kw}`if` によって導入された仮定 {anchorName mergeSortNoTerm}`h` が、1つ以上の要素を除外していることを見分けることができます。そのため「場合分けの考慮もれ」エラーは発生しません。しかし、このプログラムは常に終了するにも関わらず、構造的には再帰的ではありません。また、Lean は減少する尺度を自動的に見つけられません：
```anchorError mergeSortNoTerm
fail to show termination for
  mergeSort
with errors
failed to infer structural recursion:
Not considering parameter α of mergeSort:
  it is unchanged in the recursive calls
Not considering parameter #2 of mergeSort:
  it is unchanged in the recursive calls
Cannot use parameter xs:
  failed to eliminate recursive application
    mergeSort halves.fst


Could not find a decreasing measure.
The basic measures relate at each recursive call as follows:
(<, ≤, =: relation proved, ? all proofs failed, _: no proof attempted)
            xs #1
1) 70:11-31  ?  ?
2) 70:34-54  _  _

#1: xs.length

Please use `termination_by` to specify a decreasing measure.
```
これが停止する理由は、少なくとも2つ以上の要素を含むリストに適用された場合、{anchorName mergeSortNoTerm}`splitList` が常に入力よりも短いリストを返すからです。したがって、{anchorTerm mergeSortNoTerm}`halves.fst` と {anchorTerm mergeSortNoTerm}`halves.snd` の長さは {anchorName mergeSortNoTerm}`xs` の長さ未満となります。これは {kw}`termination_by` 節を使って表現することができます：
```anchor mergeSortGottaProveIt
def mergeSort [Ord α] (xs : List α) : List α :=
  if h : xs.length < 2 then
    match xs with
    | [] => []
    | [x] => [x]
  else
    let halves := splitList xs
    merge (mergeSort halves.fst) (mergeSort halves.snd)
termination_by xs.length
```
この節によってエラーメッセージが変化します。Leanは関数が構造的に再帰的でないと文句を言う代わりに、{lit}`(splitList xs).fst.length < xs.length` を自動的に証明できなかった旨を指摘します：
```anchorError mergeSortGottaProveIt
failed to prove termination, possible solutions:
  - Use `have`-expressions to prove the remaining goals
  - Use `termination_by` to specify a different well-founded relation
  - Use `decreasing_by` to specify your own tactic for discharging this kind of goal
α : Type u_1
xs : List α
h : ¬xs.length < 2
halves : List α × List α := splitList xs
⊢ (splitList xs).fst.length < xs.length
```

# 分割によってリストが短くなること
%%%
tag := "splitting-shortens"
%%%

{lit}`(splitList xs).snd.length < xs.length` もまた証明する必要があります。{anchorName splitList}`splitList` は2つのリストに交互に要素を追加するため、一度に両方の文を証明することが最も簡単であり、そのため証明の構造は {anchorName splitList}`splitList` 実装に用いられたアルゴリズムに従います。つまり {anchorTerm splitList_shorter_bad_ty}`∀(lst : List α), (splitList lst).fst.length < lst.length ∧ (splitList lst).snd.length < lst.length` を証明することが最も簡単です。

しかし残念なことに、この文は偽です。特に、{anchorTerm splitListEmpty}`splitList []` は {anchorTerm splitListEmpty}`([], [])` となります。出力のリストはどちらも長さが {anchorTerm ArrayMap (module:=Examples.ProgramsProofs.Arrays)}`0` で、入力のリストの長さである {anchorTerm ArrayMap (module:=Examples.ProgramsProofs.Arrays)}`0` 未満ではありません。同様に、{anchorTerm splitListOne}`splitList ["basalt"]` は {anchorTerm splitListOne}`(["basalt"], [])` に評価され、{anchorTerm splitListOne}`["basalt"]` の長さは {anchorTerm splitListOne}`["basalt"]` 未満ではありません。しかし、{anchorTerm splitListTwo}`splitList ["basalt", "granite"]` は {anchorTerm splitListTwo}`(["basalt"], ["granite"])` に評価され、出力のリストは入力リストよりも短くなります。

したがって出力されるリストの長さは必ず入力リストの長さ以下である一方で、入力リストが2つ以上要素を持つときだけ出力リストの長さが入力リストより短くなることがわかります。前者を証明し、後者に拡張することが簡単です。まず次の定理から始めます：
```anchor splitList_shorter_le0
theorem splitList_shorter_le (lst : List α) :
    (splitList lst).fst.length ≤ lst.length ∧
      (splitList lst).snd.length ≤ lst.length := by
  skip
```
```anchorError splitList_shorter_le0
unsolved goals
α : Type u_1
lst : List α
⊢ (splitList lst).fst.length ≤ lst.length ∧ (splitList lst).snd.length ≤ lst.length
```
{anchorName splitList}`splitList` はリスト上において構造的に再帰的であるため、証明は帰納法を使うべきです。{anchorName splitList}`splitList` についての構造的な再帰は帰納法による証明に完璧に合致します：帰納法の基本ケースは再帰の基本ケースに、帰納法のステップは再帰呼び出しに一致します。{kw}`induction` タクティクは2つのゴールを与えます：
```anchor splitList_shorter_le1a
theorem splitList_shorter_le (lst : List α) :
    (splitList lst).fst.length ≤ lst.length ∧
      (splitList lst).snd.length ≤ lst.length := by
  induction lst with
  | nil => skip
  | cons x xs ih => skip
```
```anchorError splitList_shorter_le1a
unsolved goals
case nil
α : Type u_1
⊢ (splitList []).fst.length ≤ [].length ∧ (splitList []).snd.length ≤ [].length
```
```anchorError splitList_shorter_le1b
unsolved goals
case cons
α : Type u_1
x : α
xs : List α
ih : (splitList xs).fst.length ≤ xs.length ∧ (splitList xs).snd.length ≤ xs.length
⊢ (splitList (x :: xs)).fst.length ≤ (x :: xs).length ∧ (splitList (x :: xs)).snd.length ≤ (x :: xs).length
```

空リストの長さは空リストの長さ以下であるため、{anchorName splitList_shorter_le2}`nil` のケースについてのゴールは単純化器を起動して {anchorName splitList}`splitList` の定義を展開するよう指示することで証明できます。同様に、{anchorName splitList_shorter_le2}`cons` の場合に {anchorName splitList}`splitList` を用いて単純化するとゴールの長さを {anchorName various}`Nat.succ` が包みます：
```anchor splitList_shorter_le2
theorem splitList_shorter_le (lst : List α) :
    (splitList lst).fst.length ≤ lst.length ∧
      (splitList lst).snd.length ≤ lst.length := by
  induction lst with
  | nil => simp [splitList]
  | cons x xs ih =>
    simp [splitList]
```
```anchorError splitList_shorter_le2
unsolved goals
case cons
α : Type u_1
x : α
xs : List α
ih : (splitList xs).fst.length ≤ xs.length ∧ (splitList xs).snd.length ≤ xs.length
⊢ (splitList xs).snd.length ≤ xs.length ∧ (splitList xs).fst.length ≤ xs.length + 1
```
これは {anchorName various}`List.length` の呼び出しがリストの先頭 {anchorTerm splitList}`x :: xs` を消費し、入力リストの長さと最初の出力リストの長さの両方で {anchorName various}`Nat.succ` に変換するからです。

Leanにおいて {anchorTerm various}`A ∧ B` は {anchorTerm various}`And A B` の略記です。{anchorName And}`And` は {anchorTerm And}`Prop` 宇宙での構造体型です。

```anchor And
structure And (a b : Prop) : Prop where
  intro ::
  left : a
  right : b
```
言いかえれば、{anchorTerm various}`A ∧ B` の証明は {anchorName AndUse}`And.intro` コンストラクタを {anchorName And}`left` フィールドの {anchorName AndUse}`A` の証明と {anchorName And}`right` フィールドの {anchorName AndUse}`B` の証明に適用したものです。

{kw}`cases` タクティクを使うと、証明をデータ型の各コンストラクタや命題の各証明に対して順番に考慮することができます。これは再帰のない {kw}`match` 式に相当します。構造体に対して {kw}`cases` を使用すると、プログラムで使用するためにパターンマッチ式が構造体のフィールドを展開するのと同じように、構造体が分解され構造体の各フィールドに対して仮定が追加されます。構造体にはコンストラクタが1つしかないため、構造体に対して {kw}`cases` を使用してもゴールが追加されることはありません。

{anchorName splitList_shorter_le3}`ih` は {lit}`List.length (splitList xs).fst ≤ List.length xs ∧ List.length (splitList xs).snd ≤ List.length xs` の証明であるため、{anchorTerm splitList_shorter_le3}`cases ih` を使うと仮定 {lit}`List.length (splitList xs).fst ≤ List.length xs` と仮定 {lit}`List.length (splitList xs).snd ≤ List.length xs` が得られます：
```anchor splitList_shorter_le3
theorem splitList_shorter_le (lst : List α) :
    (splitList lst).fst.length ≤ lst.length ∧
      (splitList lst).snd.length ≤ lst.length := by
  induction lst with
  | nil => simp [splitList]
  | cons x xs ih =>
    simp [splitList]
    cases ih
```
```anchorError splitList_shorter_le3
unsolved goals
case cons.intro
α : Type u_1
x : α
xs : List α
left✝ : (splitList xs).fst.length ≤ xs.length
right✝ : (splitList xs).snd.length ≤ xs.length
⊢ (splitList xs).snd.length ≤ xs.length ∧ (splitList xs).fst.length ≤ xs.length + 1
```

証明のゴールも {anchorName AndUse}`And` であるため、{kw}`constructor` タクティクを使って {anchorName AndUse}`And.intro` を適用し、各引数のゴールを得ることができます：
```anchor splitList_shorter_le4
theorem splitList_shorter_le (lst : List α) :
    (splitList lst).fst.length ≤ lst.length ∧
      (splitList lst).snd.length ≤ lst.length := by
  induction lst with
  | nil => simp [splitList]
  | cons x xs ih =>
    simp [splitList]
    cases ih
    constructor
```
```anchorError splitList_shorter_le4
unsolved goals
case cons.intro.left
α : Type u_1
x : α
xs : List α
left✝ : (splitList xs).fst.length ≤ xs.length
right✝ : (splitList xs).snd.length ≤ xs.length
⊢ (splitList xs).snd.length ≤ xs.length

case cons.intro.right
α : Type u_1
x : α
xs : List α
left✝ : (splitList xs).fst.length ≤ xs.length
right✝ : (splitList xs).snd.length ≤ xs.length
⊢ (splitList xs).fst.length ≤ xs.length + 1
```

ゴール {anchorTerm splitList_shorter_le5}`left` は前提 {lit}`left✝` と同一であるため、{kw}`assumption` タクティクがそれを解決します：
```anchor splitList_shorter_le5
theorem splitList_shorter_le (lst : List α) :
    (splitList lst).fst.length ≤ lst.length ∧
      (splitList lst).snd.length ≤ lst.length := by
  induction lst with
  | nil => simp [splitList]
  | cons x xs ih =>
    simp [splitList]
    cases ih
    constructor
    case left => assumption
```
```anchorError splitList_shorter_le5
unsolved goals
case cons.intro.right
α : Type u_1
x : α
xs : List α
left✝ : (splitList xs).fst.length ≤ xs.length
right✝ : (splitList xs).snd.length ≤ xs.length
⊢ (splitList xs).fst.length ≤ xs.length + 1
```


{anchorTerm splitList_shorter_le}`right` のゴールは {lit}`right✝` の前提に似ていますが、{anchorTerm le_succ_of_le}`+ 1` が入力リストの長さにのみ追加されています。不等式が成り立つことを証明する時がきました。

## 大きい辺に1を足す
%%%
tag := "le-succ-of-le"
%%%

{anchorName splitList_shorter_le}`splitList_shorter_le` の証明に必要な不等式は {anchorTerm le_succ_of_le_statement}`∀(n m : Nat), n ≤ m → n ≤ m + 1` です。{anchorTerm le_succ_of_le_statement}`n ≤ m` という仮定が導入されることで {anchorName le_succ_of_le_apply}`Nat.le.step` コンストラクタの数によって {anchorName le_succ_of_le_statement}`n` と {anchorName le_succ_of_le_statement}`m` の差を本質的に追跡することができます。したがって、この証明は基本ケースに {anchorName le_succ_of_le_apply}`Nat.le.step` を足す必要があります。

最初は、文は次のようになっています：
```anchor le_succ_of_le0
theorem Nat.le_succ_of_le : n ≤ m → n ≤ m + 1 := by
  skip
```
```anchorError le_succ_of_le0
unsolved goals
n m : Nat
⊢ n ≤ m → n ≤ m + 1
```

最初のステップは、{anchorTerm le_succ_of_le1}`n ≤ m` という前提に名前を導入することです：
```anchor le_succ_of_le1
theorem Nat.le_succ_of_le : n ≤ m → n ≤ m + 1 := by
  intro h
```
```anchorError le_succ_of_le1
unsolved goals
n m : Nat
h : n ≤ m
⊢ n ≤ m + 1
```

この証明はこの前提に対する帰納法です：
```anchor le_succ_of_le2a
theorem Nat.le_succ_of_le : n ≤ m → n ≤ m + 1 := by
  intro h
  induction h with
  | refl => skip
  | step _ ih => skip
```
{anchorName le_succ_of_le2a}`refl` で {lit}`n = m` の場合、ゴールは {lit}`n ≤ n + 1` を証明することです：
```anchorError le_succ_of_le2a
unsolved goals
case refl
n m : Nat
⊢ n ≤ n + 1
```
{anchorName le_succ_of_le2b}`step` の場合、ゴールは {anchorTerm le_succ_of_le2b}`n ≤ m + 1` を証明することで、前提は {anchorTerm le_succ_of_le2b}`n ≤ m` です：
```anchorError le_succ_of_le2b
unsolved goals
case step
n m m✝ : Nat
a✝ : n.le m✝
ih : n ≤ m✝ + 1
⊢ n ≤ m✝.succ + 1
```

{anchorName le_succ_of_le3}`refl` のケースでは、{anchorName le_succ_of_le3}`step` コンストラクタを適用できます：
```anchor le_succ_of_le3
theorem Nat.le_succ_of_le : n ≤ m → n ≤ m + 1 := by
  intro h
  induction h with
  | refl => constructor
  | step _ ih => skip
```
```anchorError le_succ_of_le3
unsolved goals
case refl
n m : Nat
⊢ n.le n
```
{anchorName Nat.le_ctors}`step` の後では {anchorName Nat.le_ctors}`refl` を使えるため、{anchorName le_succ_of_le4}`step` のゴールだけが残ります：
```anchor le_succ_of_le4
theorem Nat.le_succ_of_le : n ≤ m → n ≤ m + 1 := by
  intro h
  induction h with
  | refl => constructor; constructor
  | step _ ih => skip
```
```anchorError le_succ_of_le4
unsolved goals
case step
n m m✝ : Nat
a✝ : n.le m✝
ih : n ≤ m✝ + 1
⊢ n ≤ m✝.succ + 1
```

ステップでは、{anchorName Nat.le_ctors}`step` コンストラクタを適用するとゴールが帰納法の仮定に変わります：
```anchor le_succ_of_le5
theorem Nat.le_succ_of_le : n ≤ m → n ≤ m + 1 := by
  intro h
  induction h with
  | refl => constructor; constructor
  | step _ ih => constructor
```
```anchorError le_succ_of_le5
unsolved goals
case step
n m m✝ : Nat
a✝ : n.le m✝
ih : n ≤ m✝ + 1
⊢ n.le (m✝ + 1)
```

最終的な証明は以下の通りです：

```anchor le_succ_of_le
theorem Nat.le_succ_of_le : n ≤ m → n ≤ m + 1 := by
  intro h
  induction h with
  | refl => constructor; constructor
  | step => constructor; assumption
```

裏で何が起こっているかを明らかにするために、{kw}`apply` と {kw}`exact` タクティクを使用してどちらのコンストラクタが適用されているかを正確に示すことができます。{kw}`apply` タクティクは戻り値の型が現在のゴールに一致するような関数やコンストラクタを適用することで現在のゴールを解きます。もし関数などに引数を与えなかった場合は新たなゴールが作られますが、{kw}`exact` では失敗してしまいます。：

```anchor le_succ_of_le_apply
theorem Nat.le_succ_of_le : n ≤ m → n ≤ m + 1 := by
  intro h
  induction h with
  | refl => apply Nat.le.step; exact Nat.le.refl
  | step _ ih => apply Nat.le.step; exact ih
```

この証明をゴルフすることができます：

```anchor le_succ_of_le_golf
theorem Nat.le_succ_of_le (h : n ≤ m) : n ≤ m + 1:= by
  induction h <;> repeat (first | constructor | assumption)
```
この短いタクティクのスクリプトでは、{kw}`induction` によって導入された両方のゴールに {anchorTerm le_succ_of_le_golf}`repeat (first | constructor | assumption)` を使って対処しています。タクティク {lit}`first | T1 | T2 | ... | Tn` は {lit}`T1` から {lit}`Tn` まで順番に試してみて、最初に成功したタクティクを使うことを意味します。つまり、{anchorTerm le_succ_of_le_golf}`repeat (first | constructor | assumption)` はできる限りコンストラクタを適用し、その後仮定を使ってゴールを解こうとします。

線形算術のソルバを含む {tactic}`grind` を使うと、証明をさらに短くできます：

```anchor le_succ_of_le_grind
theorem Nat.le_succ_of_le (h : n ≤ m) : n ≤ m + 1:= by
  grind
```

最後に、この証明は再帰関数を使っても書くことができます：

```anchor le_succ_of_le_recursive
theorem Nat.le_succ_of_le : n ≤ m → n ≤ m + 1
  | .refl => .step .refl
  | .step h => .step (Nat.le_succ_of_le h)
```

証明についての各スタイルは適材適所です。詳細な証明のスクリプトは初心者がコードを読む場合や、証明のステップから何らかの洞察が得られるような場合に有用です。短く、高度に自動化された証明スクリプトは一般的に保守が容易です。なぜなら、自動化は定義やデータ型の小さな変更を柔軟に吸収し、かつロバストであることが多いからです。再帰関数は一般的に数学的証明の観点からは理解しにくく、保守もしづらいですが、対話型定理証明に取り組み始めたばかりのプログラマにとっては有用な橋渡しになります。

## 証明を完成させる
%%%
tag := "finishing-splitList-shorter-proof"
%%%

これで補助定理が両方とも証明されたため、{anchorName splitList_shorter_le5}`splitList_shorter_le` の残りの部分はすぐに完了します。現在の証明状態には、1つのゴールが残っています：
```anchorError splitList_shorter_le5
unsolved goals
case cons.intro.right
α : Type u_1
x : α
xs : List α
left✝ : (splitList xs).fst.length ≤ xs.length
right✝ : (splitList xs).snd.length ≤ xs.length
⊢ (splitList xs).fst.length ≤ xs.length + 1
```

{anchorName splitList_shorter_le}`Nat.le_succ_of_le` を {lit}`right✝` の前提と合わせて使うと、証明が完了します：

```anchor splitList_shorter_le
theorem splitList_shorter_le (lst : List α) :
    (splitList lst).fst.length ≤ lst.length ∧
      (splitList lst).snd.length ≤ lst.length := by
  induction lst with
  | nil => simp [splitList]
  | cons x xs ih =>
    simp [splitList]
    cases ih
    constructor
    case left => assumption
    case right =>
      apply Nat.le_succ_of_le
      assumption
```

次のステップはマージソートが終了することを証明するために必要な実際の定理に戻ることです：すなわち、リストが少なくとも2つの要素を持つ限り、それを分割した結果の長さは両方とももとのリスト未満という定理です。
```anchor splitList_shorter_start
theorem splitList_shorter (lst : List α) (_ : lst.length ≥ 2) :
    (splitList lst).fst.length < lst.length ∧
      (splitList lst).snd.length < lst.length := by
  skip
```
```anchorError splitList_shorter_start
unsolved goals
α : Type u_1
lst : List α
x✝ : lst.length ≥ 2
⊢ (splitList lst).fst.length < lst.length ∧ (splitList lst).snd.length < lst.length
```
パターンマッチは通常のプログラムと同様にタクティクスクリプトでもうまく機能します。{anchorName splitList_shorter_1}`lst` には少なくとも2つの要素があるため、{kw}`match` をつかって展開することができます。同時に依存パターンマッチによって型も絞り込まれます：
```anchor splitList_shorter_1
theorem splitList_shorter (lst : List α) (_ : lst.length ≥ 2) :
    (splitList lst).fst.length < lst.length ∧
      (splitList lst).snd.length < lst.length := by
  match lst with
  | x :: y :: xs =>
    skip
```
```anchorError splitList_shorter_1
unsolved goals
α : Type u_1
lst : List α
x y : α
xs : List α
x✝ : (x :: y :: xs).length ≥ 2
⊢ (splitList (x :: y :: xs)).fst.length < (x :: y :: xs).length ∧
  (splitList (x :: y :: xs)).snd.length < (x :: y :: xs).length
```
{anchorName splitList}`splitList` を使って単純化すると、{anchorName splitList_shorter_2}`x` と {anchorName splitList_shorter_2}`y` が取り除かれ、それぞれ {anchorTerm le_succ_of_le}`+ 1` が増えたリストの長さが計算されます：
```anchor splitList_shorter_2
theorem splitList_shorter (lst : List α) (_ : lst.length ≥ 2) :
    (splitList lst).fst.length < lst.length ∧
      (splitList lst).snd.length < lst.length := by
  match lst with
  | x :: y :: xs =>
    simp [splitList]
```
```anchorError splitList_shorter_2
unsolved goals
α : Type u_1
lst : List α
x y : α
xs : List α
x✝ : (x :: y :: xs).length ≥ 2
⊢ (splitList xs).fst.length < xs.length + 1 ∧ (splitList xs).snd.length < xs.length + 1
```
{anchorTerm splitList_shorter_2b}`simp` を {anchorTerm splitList_shorter_2b}`simp +arith` に置き換えると、これらの {anchorTerm le_succ_of_le}`+ 1` は削除されます。なぜなら、{anchorTerm splitList_shorter_2b}`simp +arith` は {anchorTerm Nat.lt_imp}`n + 1 < m + 1` が {anchorTerm Nat.lt_imp}`n < m` を意味することを利用するからです：
```anchor splitList_shorter_2b
theorem splitList_shorter (lst : List α) (_ : lst.length ≥ 2) :
    (splitList lst).fst.length < lst.length ∧
      (splitList lst).snd.length < lst.length := by
  match lst with
  | x :: y :: xs =>
    simp +arith [splitList]
```
```anchorError splitList_shorter_2b
unsolved goals
α : Type u_1
lst : List α
x y : α
xs : List α
x✝ : (x :: y :: xs).length ≥ 2
⊢ (splitList xs).fst.length ≤ xs.length ∧ (splitList xs).snd.length ≤ xs.length
```
これでこのゴールは {anchorName splitList_shorter}`splitList_shorter_le` にマッチし、証明が完結します：

```anchor splitList_shorter
theorem splitList_shorter (lst : List α) (_ : lst.length ≥ 2) :
    (splitList lst).fst.length < lst.length ∧
      (splitList lst).snd.length < lst.length := by
  match lst with
  | x :: y :: xs =>
    simp +arith [splitList]
    apply splitList_shorter_le
```

{anchorName mergeSort}`mergeSort` が停止することを証明するために必要な事実は、結果として得られる {anchorName AndUse}`And` から引き出すことができます：

```anchor splitList_shorter_sides
theorem splitList_shorter_fst (lst : List α) (h : lst.length ≥ 2) :
    (splitList lst).fst.length < lst.length :=
  splitList_shorter lst h |>.left

theorem splitList_shorter_snd (lst : List α) (h : lst.length ≥ 2) :
    (splitList lst).snd.length < lst.length :=
  splitList_shorter lst h |>.right
```

## より簡単な証明
%%%
tag := "splitList-shorter-le-simpler-proof"
%%%


:::paragraph
通常の帰納法ではなく、関数帰納法を使って {anchorName splitList_shorter_le_funInd1}`splitList_shorter_le` を証明できます。その結果、{anchorName splitList}`splitList` の分岐ごとに1つのケースが得られます：
```anchor splitList_shorter_le_funInd1
theorem splitList_shorter_le (lst : List α) :
    (splitList lst).fst.length ≤ lst.length ∧
      (splitList lst).snd.length ≤ lst.length := by
  fun_induction splitList with
  | case1 => skip
  | case2 x xs a b splitEq ih => skip
```
最初のケースは、{anchorName splitList}`splitList` の基底ケースに対応します。{anchorName splitList}`splitList` のアプリケーションは、_両方_ともこの最初の分岐の結果に置き換えられています：
```anchorError splitList_shorter_le_funInd1
unsolved goals
case case1
α : Type u_1
⊢ ([], []).fst.length ≤ [].length ∧ ([], []).snd.length ≤ [].length
```
2番目のケースは、{anchorName splitList}`splitList` の再帰的な分岐に一致します。帰納法の仮定に加えて、{anchorTerm splitList}`let` の値（{anchorName splitList}`splitList` 内）も前提として追跡されます：
```anchorError splitList_shorter_le_funInd1
unsolved goals
case case2
α : Type u_1
x : α
xs a b : List α
splitEq : splitList xs = (a, b)
ih : (splitList xs).fst.length ≤ xs.length ∧ (splitList xs).snd.length ≤ xs.length
⊢ (x :: b, a).fst.length ≤ (x :: xs).length ∧ (x :: b, a).snd.length ≤ (x :: xs).length
```
:::

2つ目のケースは少し複雑に見えますが、証明を完了するのに必要なものはすべて揃っています。実際、{tactic}`grind` を使うと両方のゴールをすぐに証明できます：
```anchor splitList_shorter_le_funInd2
theorem splitList_shorter_le (lst : List α) :
    (splitList lst).fst.length ≤ lst.length ∧
      (splitList lst).snd.length ≤ lst.length := by
  fun_induction splitList <;> grind
```

# マージソートが停止すること
%%%
tag := "merge-sort-terminates"
%%%

マージソートは2つの再帰呼び出しを持ち、それぞれ {anchorName splitList}`splitList` が返すサブリストに対して呼び出されます。それぞれの再帰呼び出しでは渡されるリストの長さが入力リストの長さよりも短いことを証明する必要があります。停止性の証明は通常2つのステップで書くと便利です：まずLeanが停止を検証できる命題を書き出し、それを証明します。そうでないと、命題の証明に多くの労力を費やした結果、それが再帰呼び出しの入力が小さくなることの証明に全く必要ないということだけが判明するということにもなりかねません。

{lit}`sorry` タクティクはどのようなゴール、それこそ偽のものであっても証明することができます。これは本番のコードや最終的な証明に使うことは意図されていませんが、証明やプログラムを前もって「下書き」する便利な方法です。{lit}`sorry` を使った定義や定理には警告が付きます。

{lit}`sorry` を使った {anchorName mergeSortSorry}`mergeSort` の停止引数についての最初のスケッチは、Leanが証明できなかったゴールを {kw}`have` 式にコピーすることから書き始められます。Leanにおいて、{kw}`have` は {kw}`let` に似ています。{kw}`have` を使う場合、名前を省略することができます。一般的に、{kw}`let` は興味の対象の値を参照する名前の定義のために使用され、{kw}`have` はLeanが何かしらの根拠を検索した際に見つかる命題を局所的に証明するために使用されます。この根拠は配列の検索が範囲内であることや関数が停止することなどです。
```anchor mergeSortSorry
def mergeSort [Ord α] (xs : List α) : List α :=
  if h : xs.length < 2 then
    match xs with
    | [] => []
    | [x] => [x]
  else
    let halves := splitList xs
    have : halves.fst.length < xs.length := by
      sorry
    have : halves.snd.length < xs.length := by
      sorry
    merge (mergeSort halves.fst) (mergeSort halves.snd)
termination_by xs.length
```
名前 {anchorName mergeSortSorry}`mergeSort` に対して警告が現れます：
```anchorWarning mergeSortSorry
declaration uses `sorry`
```
エラーは無いため、この命題の方向性は停止性の証明に十分です。

この証明はまず補助定理の適用からはじまります：
```anchor mergeSortNeedsGte
def mergeSort [Ord α] (xs : List α) : List α :=
  if h : xs.length < 2 then
    match xs with
    | [] => []
    | [x] => [x]
  else
    let halves := splitList xs
    have : halves.fst.length < xs.length := by
      apply splitList_shorter_fst
    have : halves.snd.length < xs.length := by
      apply splitList_shorter_snd
    merge (mergeSort halves.fst) (mergeSort halves.snd)
termination_by xs.length
```
{anchorName mergeSortNeedsGte}`splitList_shorter_fst` と {anchorName mergeSortNeedsGte}`splitList_shorter_snd` はどちらも {anchorTerm mergeSortGteStarted}`xs.length ≥ 2` の証明を必要とするため、どちらの証明も失敗します：
```anchorError mergeSortNeedsGte
unsolved goals
α : Type ?u.3
inst✝ : Ord α
xs : List α
h : ¬xs.length < 2
halves : List α × List α := ⋯
⊢ xs.length ≥ 2
```
これが証明を完成させることを確認するために、{lit}`sorry` を使いエラーになるかチェックします：
```anchor mergeSortGteStarted
def mergeSort [Ord α] (xs : List α) : List α :=
  if h : xs.length < 2 then
    match xs with
    | [] => []
    | [x] => [x]
  else
    let halves := splitList xs
    have : xs.length ≥ 2 := by sorry
    have : halves.fst.length < xs.length := by
      apply splitList_shorter_fst
      assumption
    have : halves.snd.length < xs.length := by
      apply splitList_shorter_snd
      assumption
    merge (mergeSort halves.fst) (mergeSort halves.snd)
termination_by xs.length
```
ここでも警告のみとなります。
```anchorWarning mergeSortGteStarted
declaration uses `sorry`
```

ここで有力な仮定が1つあります：{kw}`if` によって得られる {lit}`h : ¬List.length xs < 2` です。明らかに、{anchorTerm mergeSort}`xs.length < 2` でなければ {anchorTerm mergeSort}`xs.length ≥ 2` となります。{anchorTerm mergeSort}`grind` タクティクを使うとこのゴールが解決され、これでプログラムが完成します：

```anchor mergeSort
def mergeSort [Ord α] (xs : List α) : List α :=
  if h : xs.length < 2 then
    match xs with
    | [] => []
    | [x] => [x]
  else
    let halves := splitList xs
    have : xs.length ≥ 2 := by
      grind
    have : halves.fst.length < xs.length := by
      apply splitList_shorter_fst
      assumption
    have : halves.snd.length < xs.length := by
      apply splitList_shorter_snd
      assumption
    merge (mergeSort halves.fst) (mergeSort halves.snd)
termination_by xs.length
```

この関数は以下のような例でテストできます：
```anchor mergeSortRocks
#eval mergeSort ["soapstone", "geode", "mica", "limestone"]
```
```anchorInfo mergeSortRocks
["geode", "limestone", "mica", "soapstone"]
```
```anchor mergeSortNumbers
#eval mergeSort [5, 3, 22, 15]
```
```anchorInfo mergeSortNumbers
[3, 5, 15, 22]
```

# 割り算が引き算の繰り返しであること
%%%
tag := "division-as-iterated-subtraction"
%%%

掛け算が足し算の繰り返しであり、累乗が掛け算の繰り返しであるように、割り算は引き算の繰り返しとして理解することができます。{ref "recursive-functions"}[本書における再帰関数の最初の説明] では、除数が0でないときに停止する割り算を紹介していますが、Leanはこれを受け入れません。割り算が終了することを証明するためには、不等式に関する事実を使用する必要があります。

Lean は、この除算の定義が停止することを証明できません：
```anchor divTermination (module := Examples.ProgramsProofs.Div)
def div (n k : Nat) : Nat :=
  if n < k then
    0
  else
    1 + div (n - k) k
```

```anchorError divTermination (module := Examples.ProgramsProofs.Div)
fail to show termination for
  div
with errors
failed to infer structural recursion:
Not considering parameter k of div:
  it is unchanged in the recursive calls
Cannot use parameter n:
  failed to eliminate recursive application
    div (n - k) k


failed to prove termination, possible solutions:
  - Use `have`-expressions to prove the remaining goals
  - Use `termination_by` to specify a different well-founded relation
  - Use `decreasing_by` to specify your own tactic for discharging this kind of goal
k n : Nat
h✝ : ¬n < k
⊢ n - k < n
```

それはよいことです。実際に停止しないからです！{anchorName divTermination (module:=Examples.ProgramsProofs.Div)}`k` が {anchorTerm divTermination (module:=Examples.ProgramsProofs.Div)}`0` のとき、{anchorName divTermination (module:=Examples.ProgramsProofs.Div)}`n` の値は減少しません。そのため、プログラムは無限ループになります。

:::paragraph
{anchorName divRecursiveWithProof (module:=Examples.ProgramsProofs.Div)}`k` が {anchorTerm divRecursiveNeedsProof (module:=Examples.ProgramsProofs.Div)}`0` でないという証拠を受け取るように関数を書き換えると、Lean は停止性を自動で証明できます：

```anchor divRecursiveNeedsProof (module := Examples.ProgramsProofs.Div)
def div (n k : Nat) (ok : k ≠ 0) : Nat :=
  if h : n < k then
    0
  else
    1 + div (n - k) k ok
```
:::

この {anchorName divRecursiveWithProof (module:=Examples.ProgramsProofs.Div)}`div` の定義は最初の引数 {anchorName divRecursiveWithProof (module:=Examples.ProgramsProofs.Div)}`n` が再帰呼び出しのたびに小さくなることから停止します。これは {kw}`termination_by` 節を使うことで表現されます：


```anchor divRecursiveWithProof (module := Examples.ProgramsProofs.Div)
def div (n k : Nat) (ok : k ≠ 0) : Nat :=
  if h : n < k then
    0
  else
    1 + div (n - k) k ok
termination_by n
```


# 演習問題
%%%
tag := "inequalities-exercises"
%%%

{tactic}`grind` を使わずに以下の定理を証明してください：

 * すべての自然数 $`n` について、$`0 < n + 1`。
 * すべての自然数 $`n` について、$`0 \leq n`。
 * すべての自然数 $`n` と $`k` について、$`(n + 1) - (k + 1) = n - k`
 * すべての自然数 $`n` と $`k` について、$`k < n` ならば $`n \neq 0`
 * すべての自然数 $`n` について、$`n - n = 0`
 * すべての自然数 $`n` と $`k` について、$`n + 1 < k` ならば $`n < k` です。
