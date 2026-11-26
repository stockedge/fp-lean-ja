module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"

set_option verso.exampleModule "Examples.Props"

set_option pp.rawOnError true

#doc (Manual) "休憩：命題・証明・リストの添え字アクセス" =>
%%%
tag := "props-proofs-indexing"
number := false
htmlSplit := .never
file := "Interlude___-Propositions___-Proofs___-and-Indexing"
%%%

多くの言語と同様に、Lean は角括弧を配列とリストへの添え字アクセスに使います。例えば、{moduleTerm}`woodlandCritters` が以下のように定義されているとします：

```anchor woodlandCritters
def woodlandCritters : List String :=
  ["hedgehog", "deer", "snail"]
```

ここで、各要素は次のようにして展開することができます：

```anchor animals
def hedgehog := woodlandCritters[0]
def deer := woodlandCritters[1]
def snail := woodlandCritters[2]
```

しかし、4番目の要素を取り出そうとすると、実行時エラーではなくコンパイル時エラーとなります：

```anchor outOfBounds
def oops := woodlandCritters[3]
```

```anchorError outOfBounds
failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
⊢ 3 < woodlandCritters.length
```

このエラーメッセージは、Lean が {moduleTerm}`3 < woodlandCritters.length`（つまり {moduleTerm}`3 < List.length woodlandCritters`）を自動で数学的に証明しようとしたものの、それができなかったという意味です。証明できれば、ルックアップが安全であることを意味します。リストの範囲外エラーはごくありふれたバグであり、Lean はプログラミング言語と定理証明器の2つの性質を利用して、できるだけ多くのエラーを除外します。

この仕組みを理解するには、命題・証明・タクティクという3つの重要な考え方を理解する必要があります。

# 命題と証明
%%%
tag := "propositions-and-proofs"
%%%

_命題_（proposition）とは、真にも偽にもなりうる文のことです。以下の英文はすべて命題です：

 * $`1 + 1 = 2`
 * 足し算は可換です。
 * 素数は無限に存在する。
 * $`1 + 1 = 15`
 * パリはフランスの首都です。
 * ブエノスアイレスは韓国の首都です。
 * すべての鳥は飛ぶことができる。

一方で、無意味な文は命題ではありません。文法的には正しくても、以下はどれも命題ではありません：

 * 1 + 緑 = アイスクリーム
 * すべての首都は素数です。
 * 少なくとも1つのホゲはフガです。

命題は2つに分類されます：純粋に数学的なもので、私たちの概念の定義にのみ依存するものと、世界に関する事実であるものです。Leanのような定理証明器は前者のカテゴリを扱っており、ペンギンの飛行能力や都市の法的地位について語ることはありません。

_証明_（proof）とは、ある命題が真であることを説得させる論証のことです。数学的命題の場合、これらの論証はそれに関連する概念の定義と論理的論証の規則を利用します。ほとんどの証明は人々が理解できるように書かれており、多くの面倒な詳細は省かれています。Lean のような計算機による定理証明支援器は、数学者が多くの詳細を省きながら証明を書けるように設計されています。欠落している明白なステップを埋めるのはソフトウェアの責任です。これらのステップは機械的にチェックできます。これにより見落としや間違いの可能性を減らすことができます。

Leanでは、プログラムの型はそのプログラムがほかのプログラムとどのように相互作用できるかを記述したものです。例えば、{moduleTerm}`Nat → List String` という型のプログラムは、引数 {moduleTerm}`Nat` を受け取り、文字列のリストを生成する関数です。言い換えると、それぞれの型はその型を持つプログラムとしての大事なポイントを指定したものです。

実は Lean において、命題は型です。命題はその文が真であることの根拠としての大事なポイントを指定します。この根拠を提示し、それが Lean によってチェックされることで、命題が証明されます。一方で、命題が偽であれば、証明を構築することは不可能です。

たとえば、命題 $`1 + 1 = 2` は Lean で直接記述できます。この命題の根拠はコンストラクタ {moduleTerm}`rfl` です。これは_反射性_（reflexivity）の略です。数学では、全ての要素が自分自身と関係を持つとき、その関係を_反射的_（reflexive）と呼びます。これは、妥当な等式の概念を持つための基本的な要件です。{moduleTerm}`1 + 1` は {moduleTerm}`2` に計算されるため、両者は実質的に同じものです：

```anchor onePlusOneIsTwo
def onePlusOneIsTwo : 1 + 1 = 2 := rfl
```

一方で、{moduleTerm}`rfl` は偽の命題 $`1 + 1 = 15` を証明しません：

```anchor onePlusOneIsFifteen
def onePlusOneIsFifteen : 1 + 1 = 15 := rfl
```

```anchorError onePlusOneIsFifteen
Type mismatch
  rfl
has type
  ?m.16 = ?m.16
but is expected to have type
  1 + 1 = 15
```

このエラーメッセージから、{moduleTerm}`rfl` は等号についての文の両辺がすでに同じ数値である場合に2つの式が等しいことを証明できることがわかります。{moduleTerm}`1 + 1` は {moduleTerm}`2` に直接評価されるので両者は同じとみなされ、 {moduleTerm}`onePlusOneIsTwo` がLeanに受け入れられます。{moduleTerm}`Type` が {moduleTerm}`Nat` や {moduleTerm}`String`、{moduleTerm}`List (Nat × String × (Int → Float))` などのデータ構造や関数を表す型を記述するように、{moduleTerm}`Prop` は命題を記述します。

証明されると命題は_定理_（theorem）と呼ばれます。Lean では定理を宣言するときには {kw}`def` の代わりに {kw}`theorem` キーワードを使うのが一般的です。これにより、読者はどの宣言が数学的な証明であり、どの宣言が定義であるかがわかりやすくなります。一般論として、証明で重要なことは命題が真であるという根拠が存在するということであり、_どの_根拠が提示されたかということは特に重要ではありません。一方で、定義の場合、どの特定の値が選択されるかということは非常に重要です。なにしろ、足し算の定義として常に {anchorTerm SomeNats}`0` を返すものは明らかに間違っているからです。証明の詳細は後の証明にとって重要ではないため、{kw}`theorem` キーワードを使うと Lean コンパイラの並列性が高まります。

前者の例は以下のように書くこともできます:

```anchor onePlusOneIsTwoProp
def OnePlusOneIsTwo : Prop := 1 + 1 = 2

theorem onePlusOneIsTwo : OnePlusOneIsTwo := rfl
```


# タクティク
%%%
tag := "tactics"
%%%

Leanにおける証明は通常、根拠を直接示すのではなく_タクティク_（tactic）を用いて記述されます。タクティクは命題の根拠を構築する小さなプログラムのことです。これらのプログラムは証明したい文（_ゴール_（goal）とよばれます）と利用可能な仮定を用いて証明していく過程である_証明状態_（proof state）の中で実行されます。ゴールに対してタクティクを実行すると、新しいゴールを含む新しい証明状態が生まれます。すべてのゴールが証明されたとき、証明が完了します。

タクティクを使って証明を書くには、定義を {kw}`by` で始めます。{kw}`by` と書くことでこれに続くインデントされたブロックが終わるところまでLeanがタクティクモードになります。タクティクモードでは、Leanは現在の証明状態について継続的なフィードバックを提供します。タクティクを用いた {anchorTerm onePlusOneIsTwoTactics}`onePlusOneIsTwo` もかなり短いものになります：

```anchor onePlusOneIsTwoTactics
theorem onePlusOneIsTwo : 1 + 1 = 2 := by
  decide
```

{tactic}`decide` タクティクは_決定手続き_（decision procedure）を呼び出します。決定手続きとは、文が真か偽かを調べ、どちらの場合でも適切な証明を返すプログラムです。主に {anchorTerm SomeNats}`1` や {anchorTerm SomeNats}`2` のような具体的な値を扱うときに使われます。本書で扱うその他の重要なタクティクは、「簡略化する（simplify）」の略である {tactic}`simp` と、多くの定理を自動的に証明できる {tactic}`grind` です。

タクティクは多くの理由から便利です：
 1. 多くの証明は細部に至るまで書き出すと複雑で面倒になりますが、タクティクはこうした面白くない部分を自動化してくれます。
 2. タクティクで書かれた証明は柔軟な自動化によって定義の小さな変更を吸収することができるため、長期にわたるメンテナンスが容易です。
 3. 1つのタクティクで多くの異なる定理を証明することができるため、Lean が裏でタクティクを使うことでユーザが手で証明を書く手間を省くことができます。例えば、配列のルックアップにはインデックスが添え字の上限内にあることの証明が必要ですが、タクティクは通常ユーザの気を煩わすことなくその証明を構築することができます。

裏側では、添え字アクセスの表記はユーザのルックアップ操作が安全であることを証明するためにタクティクを使用します。このタクティクは、算術に関する多くの事実を考慮します。それらを局所的に既知の事実と組み合わせて、インデックスが範囲内にあることを証明しようとします。

{tactic}`simp` タクティクは Lean での証明の主戦力です。これはゴールをできるだけ単純な形に書き直します。多くの場合、この書き直しによって文が非常に単純になり、自動的に証明できます。その裏では、詳細な形式的証明が構築されますが、{tactic}`simp` を使うことでこの複雑さを隠すことができます。

{tactic}`decide` と同様に、{tactic}`grind` タクティクは証明を完了させるために使われます。SMT ソルバの手法のコレクションを使い、多種多様な定理を証明できます。{tactic}`simp` とは異なり、{tactic}`grind` は証明を完全に終えずに途中まで進めることはできません。完全に成功するか、失敗するかのどちらかです。{tactic}`grind` タクティクは非常に強力で、カスタマイズや拡張も可能です。強力で柔軟な分、定理の証明に失敗したときの出力には多くの情報が含まれます。熟練した Lean ユーザであれば、この情報を使って失敗の原因を診断できます。最初は圧倒されてしまうかもしれないため、この章では {tactic}`decide` と {tactic}`simp` のみを使います。

# 論理結合子
%%%
tag := "connectives"
%%%

論理の基本的な構成要素である「かつ」・「または」・「真」・「偽」・「～ではない」は {deftech}_論理結合子_（logical connectives）と呼ばれます。各結合子は、何がその真理の根拠となるかを定義します。例えば、「_A_かつ_B_」という文を証明するには、_A_と_B_の両方を証明しなければなりません。つまり、「_A_かつ_B_」の根拠とは、_A_の根拠と_B_の根拠の両方を含むペアのことです。同様に、「_A_または_B_」の根拠は、_A_の根拠と_B_の根拠のどちらか一方からなります。

特に、これらの結合子のほとんどはデータ型のように定義され、コンストラクタを持ちます。{anchorTerm AndProp}`A` と {anchorTerm AndProp}`B` が命題である場合、「 {anchorTerm AndProp}`A` かつ {anchorTerm AndProp}`B` 」（ {anchorTerm AndProp}`A ∧ B` と書かれます）は命題です。{anchorTerm AndProp}`A ∧ B` の根拠はコンストラクタ {anchorTerm AndIntro}`And.intro` で構成され、これは {anchorTerm AndIntro}`A → B → A ∧ B` という型を持ちます。{anchorTerm AndIntro}`A` と {anchorTerm AndIntro}`B` を具体的な命題に置き換えれば、{anchorTerm AndIntroEx}`1 + 1 = 2 ∧ "Str".append "ing" = "String"` を {anchorTerm AndIntroEx}`And.intro rfl rfl` で証明することができます。もちろん、{tactic}`decide` はやはり十分強力であるので以下のように証明してくれます：

```anchor AndIntroExTac
theorem addAndAppend : 1 + 1 = 2 ∧ "Str".append "ing" = "String" := by
  decide
```


同様に、「 {anchorTerm OrProp}`A` または {anchorTerm OrProp}`B` 」（ {anchorTerm OrProp}`A ∨ B` と書かれます）には2つのコンストラクタがあります。なぜなら、「 {anchorTerm OrProp}`A` または {anchorTerm OrProp}`B` 」の証明には、2つの命題のうちどちらか1つが真であることしか要求していないからです。このコンストラクタは {anchorTerm OrIntro1}`A → A ∨ B` 型の {anchorTerm OrIntro1}`Or.inl` と、{anchorTerm OrIntro2}`B → A ∨ B` 型の {anchorTerm OrIntro2}`Or.inr` の2つです。

含意（もし {anchorTerm impliesDef}`A` ならば {anchorTerm impliesDef}`B` である）は関数を用いて表現されます。特に、{anchorTerm impliesDef}`A` の根拠を {anchorTerm impliesDef}`B` の根拠に変換する関数は、それ自体が {anchorTerm impliesDef}`A` ならば {anchorTerm impliesDef}`B` の根拠となります。また、{anchorTerm impliesDef}`A → B` が {anchorTerm impliesDef}`¬A ∨ B` の省略形です。これは通常の含意の記述とは異なりますが、2つの定式化は等価です。

「かつ」の根拠はコンストラクタであるため、パターンマッチに使用することができます。例えば、「{anchorTerm andImpliesOr}`A` かつ {anchorTerm andImpliesOr}`B` ならば {anchorTerm andImpliesOr}`A` または {anchorTerm andImpliesOr}`B`」の証明は関数です。この関数は {anchorTerm andImpliesOr}`A` かつ {anchorTerm andImpliesOr}`B` の根拠から {anchorTerm andImpliesOr}`A`（もしくは {anchorTerm andImpliesOr}`B`）の根拠を取り出します。そして、これを使って {anchorTerm andImpliesOr}`A` または {anchorTerm andImpliesOr}`B` の根拠を生成します：

```anchor andImpliesOr
theorem andImpliesOr : A ∧ B → A ∨ B :=
  fun andEvidence =>
    match andEvidence with
    | And.intro a b => Or.inl a
```


:::table +header
*
  - 結合子
  - Lean の記法
  - 証拠
*
 -  真
 -  {anchorName connectiveTable}`True`
 -  {anchorTerm connectiveTable}`True.intro : True`

*
 -  偽
 -  {anchorName connectiveTable}`False`
 -  根拠なし

*
 -  {anchorName connectiveTable}`A` と {anchorName connectiveTable}`B`
 -  {anchorTerm connectiveTable}`A ∧ B`
 -  {anchorTerm connectiveTable}`And.intro : A → B → A ∧ B`

*
 -  {anchorName connectiveTable}`A` または {anchorName connectiveTable}`B`
 -  {anchorTerm connectiveTable}`A ∨ B`
 -  {anchorTerm connectiveTable}`Or.inl : A → A ∨ B` もしくは {anchorTerm connectiveTable}`Or.inr : B → A ∨ B`

*
 -  {anchorName connectiveTable}`A` ならば {anchorName connectiveTable}`B`
 -  {anchorTerm connectiveTable}`A → B`
 -  {anchorName connectiveTable}`A` の根拠を {anchorName connectiveTable}`B` の根拠に変換する関数

*
 -  {anchorName connectiveTable}`A` ではない
 -  {anchorTerm connectiveTable}`¬A`
 -  {anchorName connectiveTable}`A` の根拠を {anchorName connectiveTable}`False` の根拠に変換する関数


:::

{tactic}`decide` タクティクはこれらの結合子を使った定理を証明することができます。例えば以下のように使うことができます：

```anchor connectivesD
theorem onePlusOneOrLessThan : 1 + 1 = 2 ∨ 3 < 5 := by decide
theorem notTwoEqualFive : ¬(1 + 1 = 5) := by decide
theorem trueIsTrue : True := by decide
theorem trueOrFalse : True ∨ False := by decide
theorem falseImpliesTrue : False → True := by decide
```


# 引数に現れる根拠
%%%
tag := "evidence-passing"
%%%

場合によっては、リストを安全にインデックス参照するには一定の最小サイズが必要ですが、リスト自体は具体的な値ではなく変数です。このルックアップを安全にするには、リストが十分な長さであるという根拠が必要です。インデックス参照を安全にする最も簡単な方法のひとつは、データ構造へのルックアップを実行する関数に、必要な安全性の根拠を引数として取らせることです。例えば、リストの3番目の要素を返す関数は一般的には安全とは言えません。なぜなら要素の数が0、1または2個であるかもしれないからです：

```anchor thirdErr
def third (xs : List α) : α := xs[2]
```

```anchorError thirdErr
failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
α : Type ?u.5379
xs : List α
⊢ 2 < xs.length
```

しかし、インデックス操作が安全であるという証拠からなる引数を追加することで、リストが少なくとも3つの要素を持たなければならないという制約を呼び出し側に課すことができます：

```anchor third
def third (xs : List α) (ok : xs.length > 2) : α := xs[2]
```

この例では、{anchorTerm third}`xs.length > 2` は {anchorTerm third}`xs` が2つ以上の要素を_持つかどうか_をチェックするプログラムではありません。これは真でも偽でもありうる命題であり、引数 {anchorTerm third}`ok` はそれが真であることの証拠でなければなりません。

この関数が具体的なリストで呼ばれた場合、その長さはその時点で既知です。この場合、{anchorTerm thirdCritters}`by decide` は自動的にエビデンスを構築することができます：

```anchor thirdCritters
#eval third woodlandCritters (by decide)
```

```anchorInfo thirdCritters
"snail"
```


# 根拠なしの添え字アクセス
%%%
tag := "indexing-without-evidence"
%%%

インデックス操作がリストの範囲内であることを証明することが現実的でない場合には、ほかの方法があります。はてなマークを付けると戻り値の型が {anchorName thirdOption}`Option` となり、インデックスが範囲内にあれば {anchorName OptionNames}`some` 、そうでなければ {anchorName OptionNames}`none` となります。例えば以下のようにふるまいます：


```anchor thirdOption
def thirdOption (xs : List α) : Option α := xs[2]?
```

```anchor thirdOptionCritters
#eval thirdOption woodlandCritters
```

```anchorInfo thirdOptionCritters
some "snail"
```

```anchor thirdOptionTwo
#eval thirdOption ["only", "two"]
```

```anchorInfo thirdOptionTwo
none
```

:::paragraph
また、インデックスが範囲外になったときに {moduleTerm}`Option` を返すのではなく、プログラムをクラッシュさせるバージョンも存在します：

```anchor crittersBang
#eval woodlandCritters[1]!
```

```anchorInfo crittersBang
"deer"
```
:::


# 見るかもしれないメッセージ
%%%
tag := "props-proofs-indexing-messages"
%%%
{anchorTerm thirdRabbitErr}`decide` タクティクは、文が真であることだけでなく、偽であることも証明できます。要素が1つのリストに2つより多くの要素があることを証明させると、文が確かに偽であることを示すエラーを返します：

```anchor thirdRabbitErr
#eval third ["rabbit"] (by decide)
```


```anchorError thirdRabbitErr
Tactic `decide` proved that the proposition
  ["rabbit"].length > 2
is false
```


{tactic}`simp` および {tactic}`decide` タクティクは、{kw}`def` を伴う定義を自動的に展開しません。{anchorTerm onePlusOneIsStillTwo}`OnePlusOneIsTwo` を {anchorTerm onePlusOneIsStillTwo}`simp` で証明しようとすると失敗します：

```anchor onePlusOneIsStillTwo
theorem onePlusOneIsStillTwo : OnePlusOneIsTwo := by simp
```

エラーメッセージには、何もできなかったとだけ表示されます。{anchorTerm onePlusOneIsStillTwo}`OnePlusOneIsTwo` を展開しない限り、先に進めないためです：

```anchorError onePlusOneIsStillTwo
`simp` made no progress
```

{anchorTerm onePlusOneIsStillTwo2}`decide` を使っても失敗します：

```anchor onePlusOneIsStillTwo2
theorem onePlusOneIsStillTwo : OnePlusOneIsTwo := by decide
```

これも {anchorName onePlusOneIsStillTwo2}`OnePlusOneIsTwo` を展開しないためです：

```anchorError onePlusOneIsStillTwo2
failed to synthesize
  Decidable OnePlusOneIsTwo

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
```

{anchorName onePlusOneIsStillTwo}`OnePlusOneIsTwo` を定義するときに、定義を展開対象としてマークすることで {ref "abbrev-vs-def"}[{kw}`abbrev` によって問題が解決します]。

Leanがインデックス操作の安全性の根拠をコンパイル時に見つけることができない場合に発生するエラーに加えて、安全でないインデックス操作を使用する多相関数は次のようなメッセージを生成することがあります:

```anchor unsafeThird
def unsafeThird (xs : List α) : α := xs[2]!
```


```anchorError unsafeThird
failed to synthesize instance of type class
  Inhabited α

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

これは、Leanを定理を証明するための論理としてもプログラミング言語としても使えるようにするための技術的な制限によるものです。特に、少なくとも1つは値を持つような型のプログラムだけがクラッシュすることが許可されています。これは、Leanにおける命題がその真理の根拠を分類する型の一種であるためです。偽の命題にはこのような根拠はありません。もし空である型を持つプログラムがクラッシュするとしたら、そのクラッシュしたプログラムは偽の命題のための偽の根拠の一種として使われている可能性があります。

内部的には、Leanは少なくとも1つは値を持つことが知られている型のテーブルを保持しています。このエラーはある任意の型 {anchorTerm unsafeThird}`α` がその表にあるとは限らないと言っているのです。この表に追加する方法と、{anchorTerm unsafeThird}`unsafeThird` のような関数をうまく書く方法については次の章で説明します。

リストのルックアップに使われる括弧の間にスペースを入れると、別のメッセージが表示されることがあります。

```anchor extraSpace
#eval woodlandCritters [1]
```


```anchorError extraSpace
Function expected at
  woodlandCritters
but this term has type
  List String

Note: Expected a function because this term is being applied to the argument
  [1]
```

スペースを追加すると、Leanは式を関数適用として扱い、インデックスを1つの数値からなるリストとして扱います。このエラーメッセージは、Leanが {anchorTerm woodlandCritters}`woodlandCritters` を関数として扱おうとした結果です。

## 演習問題
%%%
tag := "props-proofs-indexing-exercises"
%%%

* 次の定理を {anchorTerm exercises}`rfl` を使って証明してください：{anchorTerm exercises}`2 + 3 = 5`、{anchorTerm exercises}`15 - 8 = 7`、{anchorTerm exercises}`"Hello, ".append "world" = "Hello, world"`。{anchorTerm exercises}`rfl` を使って {anchorTerm exercises}`5 < 18` を証明すると何が起きるでしょうか？それはなぜでしょうか？
* 以下の定理を {anchorTerm exercises}`by decide` を使って証明してください：{anchorTerm exercises}`2 + 3 = 5`、{anchorTerm exercises}`15 - 8 = 7`、{anchorTerm exercises}`"Hello, ".append "world" = "Hello, world"`、{anchorTerm exercises}`5 < 18`。
* リストの5番目の要素をルックアップする関数を書いてください。この関数の引数にはルックアップが安全であるという根拠を渡すようにしてください。
