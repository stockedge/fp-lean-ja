module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Induction"

#doc (Manual) "休憩：タクティク・帰納法・証明" =>
%%%
tag := "tactics-induction-proofs"
number := false
htmlSplit := .never
file := "Interlude___-Tactics___-Induction___-and-Proofs"
%%%

# 証明とユーザインタフェースについての注意
%%%
tag := "proofs-and-uis"
%%%

本書では証明の書き方について、あたかも一度に書いてLeanに提出し、Leanがエラーメッセージを返して残りの作業を説明するものであるかのように紹介しました。Leanとのやりとりは実際にはもっと楽しいものです。Leanはカーソルが移動するたびに証明に関する情報を提供し、証明を簡単にする対話的な機能も多数存在します。詳細についてはLean開発環境のドキュメントを参照してください。

本書での、証明の段階的な構築とその結果得られるメッセージの表示に焦点を当てたアプローチは、Leanのエキスパートが使う手順よりはるかに遅いとはいえ、証明を書いている最中にLeanが提供してくれる種類の対話的なフィードバックを示しています。同時に、不完全な証明が完全なものへと進化していく過程を見ることは、証明する上で有益な視点となります。証明を書くスキルが上がるにつれて、Leanのフィードバックはエラーではなく、読者自身の思考プロセスをサポートするものであると感じられるようになるでしょう。対話的なアプローチを学ぶことはとても重要です。

# 再帰と帰納法
%%%
tag := "recursion-vs-induction"
%%%

前章の関数 {anchorName plusR_succ_left (module := Examples.DependentTypes.Pitfalls)}`plusR_succ_left` と {anchorName plusR_zero_left_thm (module:=Examples.DependentTypes.Pitfalls)}`plusR_zero_left` は2つの観点から見ることができます。一方からは、他の再帰関数がリストや文字列などのデータ構造を構築するのと同じように、命題の根拠を構築する再帰関数となります。他方からは、これは_数学的帰納法_（mathematical induction）による証明でもあります。

数学的帰納法はある文が以下の2つのステップによって_すべての_自然数について証明されるという証明技法です：
 1. The statement is shown to hold for $`0`. This is called the _base case_.
 2. Under the assumption that the statement holds for some arbitrarily chosen number $`n`, it is shown to hold for $`n + 1`. This is called the _induction step_. The assumption that the statement holds for $`n` is called the _induction hypothesis_.

ある文を_すべての_自然数についてチェックすることは不可能であるため、帰納法は原理的にはどのような自然数にも拡張できる証明を書く手段を提供します。例えば、3という値について具体的な証明が必要な場合、まず基本ケースを使い、次に帰納法のステップを3回使うことで、0・1・2、そして最後に3について証明することができます。こうして、すべての自然数についての証明ができます。

# 帰納法のタクティク
%%%
tag := "induction-tactic"
%%%

{anchorName plusR_zero_left_done (module:=Examples.DependentTypes.Pitfalls)}`congrArg` のような補助関数を使用する再帰関数として帰納法による証明を書くことは、証明の背後にある意図を表現するにあたっては必ずしも良い仕事ではありません。再帰関数は確かに帰納法の構造を持っていますが、これは証明を_エンコード_したものと見なすべきでしょう。さらに、Leanのタクティクシステムは、再帰関数を明示的に記述する時には利用できない、証明の構築を自動化する多くの機会を提供します。Leanは1つのタクティクブロックで帰納法による証明全体を実行できる帰納法用の_タクティク_を提供しています。裏では、Leanは帰納法の使用に対応する再帰関数を構築しています。

To prove {anchorName plusR_zero_left_done (module:=Examples.DependentTypes.Pitfalls)}`plusR_zero_left` with the {kw}`induction` tactic, begin by writing its signature (using {kw}`theorem`, because this really is a proof).
Then, use {anchorTerm plusR_ind_zero_left_1}`by induction k` as the body of the definition:
```anchor plusR_ind_zero_left_1
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k
```
出力されるメッセージでは2つのゴールが示されます：
```anchorError plusR_ind_zero_left_1
unsolved goals
case zero
⊢ 0 = Nat.plusR 0 0

case succ
n✝ : Nat
a✝ : n✝ = Nat.plusR 0 n✝
⊢ n✝ + 1 = Nat.plusR 0 (n✝ + 1)
```
タクティクブロックはLeanの型チェッカがファイルを処理する間に実行されるプログラムであり、C言語のプリプロセッサマクロをより強力にしたようなものです。これらのタクティクは実際のプログラムを生成します。

タクティク言語ではゴールは複数になることがあります。それぞれのゴールは型といくつかの仮定から構成されます。これらはアンダースコアをプレースホルダとして使った場合と似ています。すなわち、ゴールの型は証明されるものを、仮定はスコープ内で使用できるものをそれぞれ表します。ゴール {lit}`case zero` の場合、仮定は無く、型は {anchorTerm others}`Nat.zero = Nat.plusR 0 Nat.zero` となり、これは定理の {anchorName plusR_ind_zero_left_1}`k` を {anchorTerm others}`0` に置き換えた文です。ゴール {lit}`case succ` では、{lit}`n✝` と {lit}`n_ih✝` という2つの仮定があります。裏では、{anchorTerm plusR_ind_zero_left_1}`induction` タクティクによって全体の型を絞り込む依存パターンマッチが作成され、{lit}`n✝` はそのパターンにおける {anchorName others}`Nat.succ` の引数を表しています。仮定 {lit}`n_ih✝` は生成された関数を {lit}`n✝` に対して再帰的に呼び出した結果を表します。その型は定理の全体的な型に対して、ただ {anchorName plusR_ind_zero_left_1}`k` の代わりに {lit}`n✝` にしただけのものです。ゴール {lit}`case succ` の一部として満たされる型は、定理全体の型に対して、{anchorName plusR_ind_zero_left_1}`k` の代わりに {lit}`Nat.succ n✝` にしたものです。

{anchorTerm plusR_ind_zero_left_1}`induction` タクティクを使用した結果得られた2つのゴールは数学的帰納法の説明における基本ケースと帰納法のステップに相当します。基本ケースは {lit}`case zero` です。{lit}`case succ` では、{lit}`n_ih✝` が帰納法の仮定に、{lit}`case succ` の全体が帰納法のステップにそれぞれ相当します。

この証明の記述にあたっての次のステップは2つのゴールに対して順番に焦点を当てることです。{kw}`do` ブロックにおいて {anchorTerm others}`pure ()` を使うことで「何もしない」ことを示すことができるように、タクティク言語には {kw}`skip` という文があり、これも何もしません、これはLeanの構文がタクティクを要求しているものの、まだどれを使うべきか明確でない場合に使うことができます。{kw}`with` を {kw}`induction` 文の最後に追加すると、パターンマッチに似た構文になります：
```anchor plusR_ind_zero_left_2a
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => skip
  | succ n ih => skip
```
2つの {kw}`skip` 文にはそれぞれメッセージが関連付けられます。1つ目は基本ケースについて示しています：
```anchorError plusR_ind_zero_left_2a
unsolved goals
case zero
⊢ 0 = Nat.plusR 0 0
```
2つ目は帰納法のステップについて示しています：
```anchorError plusR_ind_zero_left_2b
unsolved goals
case succ
n : Nat
ih : n = Nat.plusR 0 n
⊢ n + 1 = Nat.plusR 0 (n + 1)
```
帰納法のステップにて、ダガーが付いたアクセスできない名前は {lit}`succ` の後に置いた名前、すなわち {anchorName plusR_ind_zero_left_2a}`n` と {anchorName plusR_ind_zero_left_2a}`ih` によって置き換えられています。

The cases after {kw}`induction`{lit}` ...`{kw}`with` are not patterns: they consist of the name of a goal followed by zero or more names.
The names are used for assumptions introduced in the goal; it is an error to provide more names than the goal introduces:
```anchor plusR_ind_zero_left_3
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => skip
  | succ n ih lots of names => skip
```
```anchorError plusR_ind_zero_left_3
Too many variable names provided at alternative `succ`: 5 provided, but 2 expected
```

基本ケースに焦点を当てると、再帰関数の中での場合と同じように、{kw}`rfl` タクティクが {kw}`induction` タクティクの中でもうまく機能します：
```anchor plusR_ind_zero_left_4
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih => skip
```
この証明の再帰関数によるものでは、型注釈によって期待される型が理解しやすいものになっていました。タクティク言語ではゴールを解きやすくするための具体的な変換方法がいくつもあります。{kw}`unfold` タクティクは定義された名前をその定義に置き換えます：
```anchor plusR_ind_zero_left_5
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    unfold Nat.plusR
```
これで、ゴールの等式の右辺は {anchorTerm others}`Nat.plusR 0 (Nat.succ n)` ではなく {anchorTerm others}`Nat.plusR 0 n + 1` になりました：
```anchorError plusR_ind_zero_left_5
unsolved goals
case succ
n : Nat
ih : n = Nat.plusR 0 n
⊢ n + 1 = Nat.plusR 0 n + 1
```

{anchorName plusR_succ_left (module:=Examples.DependentTypes.Pitfalls)}`congrArg` のような関数や {anchorTerm appendR (module:=Examples.DependentTypes.Pitfalls)}`▸` のような演算子に訴える代わりに、証明のゴールを等号の証明によって変換することができるタクティクがあります。最も重要なものの1つが {kw}`rw` で、これは等号の証明のリストを受け取り、各等式の左辺に対応するゴールの式を右辺で置き換えます。これは {anchorName plusR_ind_zero_left_6}`plusR_zero_left` にてほとんど正しく機能します：
```anchor plusR_ind_zero_left_6
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    unfold Nat.plusR
    rw [ih]
```
しかし、書き換えの方向性が誤っていました。{anchorName others}`n` を {anchorTerm others}`Nat.plusR 0 n` に置き換えたことでゴールの複雑性は減るどころかむしろ増えました：
```anchorError plusR_ind_zero_left_6
unsolved goals
case succ
n : Nat
ih : n = Nat.plusR 0 n
⊢ Nat.plusR 0 n + 1 = Nat.plusR 0 (Nat.plusR 0 n) + 1
```
This can be remedied by placing a left arrow before {anchorName plusR_zero_left_done}`ih` in the call to {kw}`rw`, which instructs it to replace the right-hand side of the equality with the left-hand side:

```anchor plusR_zero_left_done
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    unfold Nat.plusR
    rw [←ih]
```
この書き換えによって等式の両辺が同一になり、Leanはこれをもって {kw}`rfl` を処理します。これで証明は完了です。

# タクティクゴルフ
%%%
tag := "tactic-golf"
%%%

ここまでのところ、タクティク言語はその真価をまだ発揮していません。上記の証明は再帰関数より短くありません；これは完全なLeanの言語ではなく、ドメイン固有の言語で書かれているに過ぎません。しかし、タクティクを使った証明はより短く、より簡単で、より保守しやすいものになります。ゴルフでスコアが低い方が良いように、タクティクゴルフでは証明が短い方が良いです。

{anchorName plusR_zero_left_golf_1}`plusR_zero_left` の帰納法のステップは単純化のためのタクティク {tactic}`simp` を使って証明することができます。{tactic}`simp` を単独で使っても役に立ちません：
```anchor plusR_zero_left_golf_1
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp
```
```anchorError plusR_zero_left_golf_1
`simp` made no progress
```
しかし、{tactic}`simp` は定義の集まりを使用するように設定することができます。{kw}`rw` と同様に、これらの引数はリストで提供します。{tactic}`simp` に {anchorName plusR_zero_left_golf_1}`Nat.plusR` の定義を考慮するよう依頼すると、よりシンプルなゴールにたどり着きます：
```anchor plusR_zero_left_golf_2
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp [Nat.plusR]
```
```anchorError plusR_zero_left_golf_2
unsolved goals
case succ
n : Nat
ih : n = Nat.plusR 0 n
⊢ n = Nat.plusR 0 n
```
特に、このゴールは帰納法の仮定と同じものになりました。単純な等式を自動的に証明するだけでなく、単純化は {anchorTerm others}`Nat.succ A = Nat.succ B` のようなゴールを {anchorTerm others}`A = B` に自動的に置き換えます。帰納法の仮定 {anchorName plusR_zero_left_golf_3}`ih` はまさに（exactly）正しい型を持っているため、{kw}`exact` タクティクによってその仮定を使うべきであることを示すことができます：

```anchor plusR_zero_left_golf_3
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp [Nat.plusR]
    exact ih
```

しかし、{kw}`exact` の使用はやや脆弱です。証明を「ゴルフ」している最中に帰納法の仮定の名前の変更があり得るため、この証明が機能しなくなる原因になります。{kw}`assumption` タクティクは仮定のうちの_どれか_がゴールにマッチすれば、それによって現在のゴールを解決します：

```anchor plusR_zero_left_golf_4
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp [Nat.plusR]
    assumption
```

この証明は展開と明示的な書き換えを行った以前の証明よりも短くありません。しかし、{tactic}`simp` が多くの種類のゴールを解決できるという事実を利用して、一連の変換を変換をより短くすることができます。最初のステップは {kw}`induction` の後ろの {kw}`with` を削除することです。構造化された読みやすい証明のためには、{kw}`with` 構文は便利です。ケースが欠けていれば文句を言い、帰納法の構造を明確に示すことができます。しかし、証明を短くするには、もっと自由なアプローチが必要になることがよくあります。

Using {kw}`induction` without {kw}`with` simply results in a proof state with two goals.
The {kw}`case` tactic can be used to select one of them, just as in the branches of the {kw}`induction`{lit}` ...`{kw}`with` tactic.
In other words, the following proof is equivalent to the prior proof:

```anchor plusR_zero_left_golf_5
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k
  case zero => rfl
  case succ n ih =>
    simp [Nat.plusR]
    assumption
```

ゴールを1つ持つコンテキスト（つまり {anchorTerm plusR_zero_left_golf_6a}`k = Nat.plusR 0 k` ）では、{anchorTerm plusR_zero_left_golf_5}`induction k` タクティクは2つのゴールを生成します。一般的には、タクティクはエラーで失敗するかあるゴールを0個以上の新しいゴールに変換します。それぞれの新しいゴールは証明すべきことが残っていることを表します。もしその結果ゴールが0個になれば、そのタクティクは成功であり、その部分の証明は終わったことになります。

The {kw}`<;>` operator takes two tactics as arguments, resulting in a new tactic.
{lit}`T1 `{kw}`<;>`{lit}` T2` applies {lit}`T1` to the current goal, and then applies {lit}`T2` in _all_ goals created by {lit}`T1`.
In other words, {kw}`<;>` enables a general tactic that can solve many kinds of goals to be used on multiple new goals all at once.
One such general tactic is {tactic}`simp`.

{tactic}`simp` はこの証明の基本ケースの完成と帰納法のステップを進めることの両方を行うことができるため、{kw}`induction` と {kw}`<;>` と一緒に使うことで証明を短縮することができます：
```anchor plusR_zero_left_golf_6a
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k <;> simp [Nat.plusR]
```
この結果、ゴールはただ1つ、変換された帰納法のステップだけとなります：
```anchorError plusR_zero_left_golf_6a
unsolved goals
case succ
n✝ : Nat
a✝ : n✝ = Nat.plusR 0 n✝
⊢ n✝ = Nat.plusR 0 n✝
```
このゴールで {kw}`assumption` を実行すれば証明が完了します：

```anchor plusR_zero_left_golf_6
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k <;> simp [Nat.plusR] <;> assumption
```
ここで {lit}`ih` が明示的に名付けられていないため、{kw}`exact` は使えないでしょう。

初心者にとって、この証明は読みやすくはありません。しかし、熟練したユーザにとって {tactic}`simp` のような強力なタクティクで多くの単純なケースを処理し、証明のテキストを興味深いケースに集中させることはよくあるパターンです。さらに、このような証明は、証明に関係する関数やデータ型の小さな変更に対して頑強である傾向があります。タクティクゴルフゲームは、証明を書く時のセンスとスタイルを磨くことに役立ちます。

# 他のデータ型への帰納法
%%%
tag := "induction-other-types"
%%%

数学的帰納法は {anchorName others}`Nat.zero` の基本ケースと {anchorName others}`Nat.succ` の帰納法のステップを提供することで自然数についての文を証明します。帰納法の原理はほかのデータ型でも有効です。再帰引数を持たないコンストラクタが基本ケースを形成し、再帰引数を持つコンストラクタが帰納法のステップを形成します。帰納法によって証明を実行できるこの能力がまさにこれらのデータ型を_帰納的_データ型と呼ぶ所以です。

その一例が二分木に対する帰納法です。二分木に対する帰納法は、ある文が以下の2つのステップによって_すべての_二分木について証明されるという証明技法です：
 1. The statement is shown to hold for {anchorName TreeCtors}`BinTree.leaf`. This is called the base case.
 2. Under the assumption that the statement holds for some arbitrarily chosen trees {anchorName TreeCtors}`l` and {anchorName TreeCtors}`r`, it is shown to hold for {anchorTerm TreeCtors}`BinTree.branch l x r`, where {anchorName TreeCtors}`x` is an arbitrarily-chosen new data point. This is called the _induction step_. The assumptions that the statement holds for {anchorName TreeCtors}`l` and {anchorName TreeCtors}`r` are called the _induction hypotheses_.

{anchorName BinTree_count}`BinTree.count` は木にある枝の数を数えます：

```anchor BinTree_count
def BinTree.count : BinTree α → Nat
  | .leaf => 0
  | .branch l _ r =>
    1 + l.count + r.count
```
{ref "leading-dot-notation"}[木のコピー] は木の枝の数を変えません。これは木に対する帰納法を使って証明できます。最初のステップは定義を述べて {kw}`induction` を呼び出すことです：
```anchor mirror_count_0a
theorem BinTree.mirror_count (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t with
  | leaf => skip
  | branch l x r ihl ihr => skip
```
基本ケースは葉のコピーの数の計上は、もとの葉の数の計上と同じということを述べています：
```anchorError mirror_count_0a
unsolved goals
case leaf
α : Type
⊢ leaf.mirror.count = leaf.count
```
帰納法のステップでは、左と右の部分木のコピーをしても枝の数に影響がないという仮定を許し、これらの部分木を含んだ木をコピーしても全体の枝の数が保たれるという証明を要求します：
```anchorError mirror_count_0b
unsolved goals
case branch
α : Type
l : BinTree α
x : α
r : BinTree α
ihl : l.mirror.count = l.count
ihr : r.mirror.count = r.count
⊢ (l.branch x r).mirror.count = (l.branch x r).count
```


基本ケースは真です。というのも {anchorName mirror_count_1}`leaf` をコピーすると {anchorName mirror_count_1}`leaf` になり、式の左右は定義上同値になるからです。これは {tactic}`simp` を使って {anchorName mirror_count_1}`BinTree.mirror` を展開する命令で表現できます：
```anchor mirror_count_1
theorem BinTree.mirror_count (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t with
  | leaf => simp [BinTree.mirror]
  | branch l x r ihl ihr => skip
```
帰納法のステップでは、ゴールの中に帰納法の仮定とすぐに一致するものはありません。{anchorName mirror_count_2}`BinTree.count` と {anchorName mirror_count_2}`BinTree.mirror` の定義を使って単純化すると、関係性が明らかになります：
```anchor mirror_count_2
theorem BinTree.mirror_count (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t with
  | leaf => simp [BinTree.mirror]
  | branch l x r ihl ihr =>
    simp [BinTree.mirror, BinTree.count]
```
```anchorError mirror_count_2
unsolved goals
case branch
α : Type
l : BinTree α
x : α
r : BinTree α
ihl : l.mirror.count = l.count
ihr : r.mirror.count = r.count
⊢ 1 + r.mirror.count + l.mirror.count = 1 + l.count + r.count
```
帰納法の仮定がどちらもゴールの左辺を右辺の近いものに書き換えるために使うことができます：
```anchor mirror_count_3
theorem BinTree.mirror_count (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t with
  | leaf => simp [BinTree.mirror]
  | branch l x r ihl ihr =>
    simp [BinTree.mirror, BinTree.count]
    rw [ihl, ihr]
```
```anchorError mirror_count_3
unsolved goals
case branch
α : Type
l : BinTree α
x : α
r : BinTree α
ihl : l.mirror.count = l.count
ihr : r.mirror.count = r.count
⊢ 1 + r.count + l.count = 1 + l.count + r.count
```

The {tactic}`simp` tactic can use additional arithmetic identities when passed the {anchorTerm mirror_count_4}`+arith` option.
It is enough to prove this goal, yielding:

```anchor mirror_count_4
theorem BinTree.mirror_count (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t with
  | leaf => simp [BinTree.mirror]
  | branch l x r ihl ihr =>
    simp [BinTree.mirror, BinTree.count]
    rw [ihl, ihr]
    simp +arith
```

展開される定義に加えて、単純化器は証明ゴールを単純化する間に書き換えとして使用する等式証明の名前を渡すこともできます。{anchorName mirror_count_5}`BinTree.mirror_count` は以下のように書くこともできます：

```anchor mirror_count_5
theorem BinTree.mirror_count (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t with
  | leaf => simp [BinTree.mirror]
  | branch l x r ihl ihr =>
    simp +arith [BinTree.mirror, BinTree.count, ihl, ihr]
```
As proofs grow more complicated, listing assumptions by hand can become tedious.
Furthermore, manually writing assumption names can make it more difficult to re-use proof steps for multiple subgoals.
The argument {lit}`*` to {tactic}`simp` or {kw}`simp +arith` instructs them to use _all_ assumptions while simplifying or solving the goal.
In other words, the proof could also be written:

```anchor mirror_count_6
theorem BinTree.mirror_count (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t with
  | leaf => simp [BinTree.mirror]
  | branch l x r ihl ihr =>
    simp +arith [BinTree.mirror, BinTree.count, *]
```
どちらの分岐も単純化器を使用しているため、証明は以下のように簡約されます：

```anchor mirror_count_7
theorem BinTree.mirror_count (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t <;> simp +arith [BinTree.mirror, BinTree.count, *]
```

# The {lit}`grind` Tactic
%%%
tag := "grind"
%%%

The {tactic}`grind` tactic can automatically prove many theorems.
Like {tactic}`simp`, it accepts an optional list of additional facts to take into consideration or functions to unfold; unlike {tactic}`simp`, it automatically takes local hypotheses into consideration.
Additionally, {tactic}`grind`'s support for reasoning about specific mathematical domains is far stronger than {tactic}`simp`'s arithmetic support.
The proof of {anchorName mirror_count_8}`BinTree.mirror_count` can rewritten to use {tactic}`grind`:
```anchor mirror_count_8
theorem BinTree.mirror_count (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t <;> grind [BinTree.mirror, BinTree.count]
```

Because the proofs in this book are fairly modest, most of them do not provide an opportunity for {tactic}`grind` to show its full power.
However, it is very convenient in some of the later proofs in the book.

# 演習問題
%%%
tag := "tactics-induction-proofs-exercises"
%%%

 * Prove {anchorName plusR_succ_left (module:=Examples.DependentTypes.Pitfalls)}`plusR_succ_left` using the {kw}`induction`{lit}` ...`{kw}`with` tactic.
 * Rewrite the proof of {anchorName plusR_succ_left (module:=Examples.DependentTypes.Pitfalls)}`plusR_succ_left` to use {kw}`<;>` in a single line.
 * Prove that appending lists is associative using induction on lists:
   ```anchorTerm ex
   theorem List.append_assoc (xs ys zs : List α) :
       xs ++ (ys ++ zs) = (xs ++ ys) ++ zs
   ```
