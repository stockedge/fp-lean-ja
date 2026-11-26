module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.FunctorApplicativeMonad"

#doc (Manual) "構造体と継承" =>
%%%
tag := "structure-inheritance"
file := "Structures-and-Inheritance"
%%%

{anchorName ApplicativeLaws}`Functor` と {anchorName ApplicativeLaws}`Applicative` 、{anchorName ApplicativeLaws}`Monad` の完全な定義を理解するためには、構造体の継承というLeanの機能が必要になります。構造体の継承は、ある構造体型にフィールドを追加した別の構造体のインタフェースを提供することを可能にします。これは明確な分類学的な関係を持つ概念をモデル化するときに便利です。例えば、神話上の生き物のモデルを考えてみましょう。その中には大きいものも居れば、小さいものも居ます：

```anchor MythicalCreature
structure MythicalCreature where
  large : Bool
deriving Repr
```
裏側では、{anchorName MythicalCreature}`MythicalCreature` 構造体を定義すると {anchorName MythicalCreatureMore}`mk` というコンストラクタを1つだけ持つ帰納型が作られます：
```anchor MythicalCreatureMk
#check MythicalCreature.mk
```
```anchorInfo MythicalCreatureMk
MythicalCreature.mk (large : Bool) : MythicalCreature
```
同様に、コンストラクタから実際のフィールドを取り出す関数 {anchorName MythicalCreatureLarge}`MythicalCreature.large` が作られます：
```anchor MythicalCreatureLarge
#check MythicalCreature.large
```
```anchorInfo MythicalCreatureLarge
MythicalCreature.large (self : MythicalCreature) : Bool
```

ほとんどの昔話において、それぞれの怪物は何らかの方法で倒すことができます。怪物の説明文には、大型かどうかと共に、この情報を含めるべきでしょう：

```anchor Monster
structure Monster extends MythicalCreature where
  vulnerability : String
deriving Repr
```
先頭行に含まれる {anchorTerm Monster}`extends MythicalCreature` はすべての怪物もまた神話的であると述べています。{anchorName Monster}`Monster` を定義するには、{anchorName Monster}`MythicalCreature` のフィールドと {anchorName Monster}`Monster` のフィールドの両方を提供しなければなりません。トロールは大型の怪物で、その弱点は日光です：

```anchor troll
def troll : Monster where
  large := true
  vulnerability := "sunlight"
```

裏側では、継承は合成を用いて実装されています。コンストラクタ {anchorName MonsterMk}`Monster.mk` は {anchorName Monster}`MythicalCreature` を引数に取ります：
```anchor MonsterMk
#check Monster.mk
```
```anchorInfo MonsterMk
Monster.mk (toMythicalCreature : MythicalCreature) (vulnerability : String) : Monster
```
In addition to defining functions to extract the value of each new field, a function {anchorTerm MonsterToCreature}`Monster.toMythicalCreature` is defined with type {anchorTerm MonsterToCreature}`Monster → MythicalCreature`.
This can be used to extract the underlying creature.

Leanにおける継承の階層の移動はオブジェクト指向言語におけるアップキャストとは異なります。アップキャスト演算子は派生クラスの値を親クラスのインスタンスとして扱いますが、値自体は中身も構造もそのままです。しかしLeanでは、継承階層を上がることで実際にその中に含まれる情報を削除します。このことを実際に見るために、{anchorTerm evalTrollCast}`troll.toMythicalCreature` の評価結果を考察してみましょう：
```anchor evalTrollCast
#eval troll.toMythicalCreature
```
```anchorInfo evalTrollCast
{ large := true }
```
{anchorName MythicalCreature}`MythicalCreature` のフィールドだけが残ります。


{kw}`where` 構文と同様に、フィールド名を伴った波括弧記法でも構造体の継承が機能します：

```anchor troll2
def troll : Monster := {large := true, vulnerability := "sunlight"}
```
その一方で、基礎となるコンストラクタに委譲する無名の角括弧記法では内部構造があらわになります：
```anchor wrongTroll1
def troll : Monster := ⟨true, "sunlight"⟩
```
```anchorError wrongTroll1
Application type mismatch: The argument
  true
has type
  Bool
but is expected to have type
  MythicalCreature
in the application
  Monster.mk true
```
ここでは {anchorName troll3}`true` で {anchorName MythicalCreatureMk}`MythicalCreature.mk` が起動するようにもう1つ角括弧が必要になります：

```anchor troll3
def troll : Monster := ⟨⟨true⟩, "sunlight"⟩
```


Lean's dot notation is capable of taking inheritance into account.
In other words, the existing {anchorName trollLargeNoDot}`MythicalCreature.large` can be used with a {anchorName Monster}`Monster`, and Lean automatically inserts the call to {anchorTerm MonsterToCreature}`Monster.toMythicalCreature` before the call to {anchorName trollLargeNoDot}`MythicalCreature.large`.
However, this only occurs when using dot notation, and applying the field lookup function using normal function call syntax results in a type error:
```anchor trollLargeNoDot
#eval MythicalCreature.large troll
```
```anchorError trollLargeNoDot
Application type mismatch: The argument
  troll
has type
  Monster
but is expected to have type
  MythicalCreature
in the application
  MythicalCreature.large troll
```
ドット記法はユーザ定義関数に対しても継承を考慮にいれることができます。小さい生き物とは、大きくない生き物のことです：

```anchor small
def MythicalCreature.small (c : MythicalCreature) : Bool := !c.large
```
Evaluating {anchorTerm smallTroll}`troll.small` yields {anchorTerm smallTroll}`false`, while attempting to evaluate {anchorTerm smallTrollWrong}`MythicalCreature.small troll` results in:
```anchorError smallTrollWrong
Application type mismatch: The argument
  troll
has type
  Monster
but is expected to have type
  MythicalCreature
in the application
  MythicalCreature.small troll
```

# 多重継承
%%%
tag := "multiple-structure-inheritance"
%%%

ヘルパーとは神話上の生き物で、適切な報酬が与えられれば援助を提供してくれます：

```anchor Helper
structure Helper extends MythicalCreature where
  assistance : String
  payment : String
deriving Repr
```
例えば、_ニッセ_は小さな妖精の一種で、おいしいおかゆをあげると家の手伝いをしてくれると言われています：

```anchor elf
def nisse : Helper where
  large := false
  assistance := "household tasks"
  payment := "porridge"
```

もし従えることができれば、トロールは優秀なヘルパーになります。トロールは畑一面をすべて耕すのに1晩でできるほどパワフルですが、彼らの生活を満足させるためにはヤギの模型が必要です。怪物のような助っ人は、ヘルパーでもある怪物のことです：

```anchor MonstrousAssistant
structure MonstrousAssistant extends Monster, Helper where
deriving Repr
```
この構造体型の値は、親である両方の構造体のフィールドをすべて埋めなければなりません：

```anchor domesticatedTroll
def domesticatedTroll : MonstrousAssistant where
  large := true
  assistance := "heavy labor"
  payment := "toy goats"
  vulnerability := "sunlight"
```

どちらの親構造体型も {anchorName MythicalCreature}`MythicalCreature` を継承しています。もし単純に多重継承を実装しようとすると、{anchorName MythicalCreature}`large` を {anchorName MonstrousAssistant}`MonstrousAssistant` から取得する際の経路が不明確になるという「菱形継承問題」が発生する可能性があります。{lit}`large` は含まれている {anchorName Monster}`Monster` と、それとも {anchorName Helper}`Helper` のどちらから取るべきしょうか？Leanでは、新しい構造体が両方の親を直接含むのではなく、最初に指定された親の親構造体へのパスが取得され、そののちに親構造で追加されたフィールドがコピーされるという解決策を取っています。

これは {anchorName MonstrousAssistant}`MonstrousAssistant` のコンストラクタのシグネチャを調べればわかります：
```anchor checkMonstrousAssistantMk
#check MonstrousAssistant.mk
```
```anchorInfo checkMonstrousAssistantMk
MonstrousAssistant.mk (toMonster : Monster) (assistance payment : String) : MonstrousAssistant
```
このコンストラクタは {anchorName Monster}`Monster` と、{anchorName MythicalCreature}`MythicalCreature` に {anchorName Helper}`Helper` で導入されている2つのフィールドを引数に取ります。同じように、{anchorName MonstrousAssistantMore}`MonstrousAssistant.toMonster` はコンストラクタからただ {anchorName Monster}`Monster` を取り出すだけですが、{anchorName printMonstrousAssistantToHelper}`MonstrousAssistant.toHelper` には取り出せる {anchorName Helper}`Helper` がありません。{kw}`#print` コマンドからこの実装を明らかにすることができます：
```anchor printMonstrousAssistantToHelper
#print MonstrousAssistant.toHelper
```
```anchorInfo printMonstrousAssistantToHelper
@[reducible] def MonstrousAssistant.toHelper : MonstrousAssistant → Helper :=
fun self => { toMythicalCreature := self.toMythicalCreature, assistance := self.assistance, payment := self.payment }
```
この関数は {anchorName MonstrousAssistant}`MonstrousAssistant` のフィールドから {anchorName Helper}`Helper` を作成しています。{lit}`@[reducible]` 属性は {kw}`abbrev` を同じ効果を持ちます。

## デフォルト宣言
%%%
tag := "inheritance-defaults"
%%%

ある構造体が別の構造体を継承する場合、デフォルトのフィールド定義は親構造体のフィールドを子構造体のフィールドをもとにインスタンス化することができます。クリーチャーが大きいかどうかよりもより詳細なサイズが必要な場合、サイズを記述する専用のデータ型を継承と一緒に使用することができ、{anchorName MythicalCreature}`large` フィールドを {anchorName SizedCreature}`size` フィールドの内容から計算するような構造体を生み出します：

```anchor SizedCreature
inductive Size where
  | small
  | medium
  | large
deriving BEq

structure SizedCreature extends MythicalCreature where
  size : Size
  large := size == Size.large
```
しかし、このデフォルト定義はあくまでデフォルトで与えられる定義にすぎません。C#やScalaのような言語でのプロパティ継承とは異なり、この子構造体の定義は {anchorName MythicalCreature}`large` に特定の値が与えられない場合にのみ使用されるため、無意味な結果が生じることもあります：

```anchor nonsenseCreature
def nonsenseCreature : SizedCreature where
  large := false
  size := .large
```
子構造が親構造から逸脱してはならない場合、いくつかの手段があります：

 1. Documenting the relationship, as is done for {anchorName SizedCreature}`BEq` and {anchorName MonstrousAssistantMore}`Hashable`
 2. Defining a proposition that the fields are related appropriately, and designing the API to require evidence that the proposition is true where it matters
 3. Not using inheritance at all

2番目の選択肢は以下のような感じです：

```anchor sizesMatch
abbrev SizesMatch (sc : SizedCreature) : Prop :=
  sc.large = (sc.size == Size.large)
```
Note that a single equality sign is used to indicate the equality _proposition_, while a double equality sign is used to indicate a function that checks equality and returns a {anchorName MythicalCreature}`Bool`.
{anchorName sizesMatch}`SizesMatch` is defined as an {kw}`abbrev` because it should automatically be unfolded in proofs, so that {tactic}`decide` can see the equality that should be proven.

_ハルダー_は中くらいの大きさの神話上の生き物です。もっと言うと人間と同じ大きさの生き物です。{anchorName huldresize}`huldre` の2つの大きさについてのフィールドは互いに一致します：

```anchor huldresize
def huldre : SizedCreature where
  size := .medium

example : SizesMatch huldre := by
  decide
```


## 型クラスの継承
%%%
tag := "type-class-inheritance"
%%%

型クラスは、裏側では構造体だったのでした。新しい型クラスの定義は新しい構造体を定義し、インスタンスの定義はその構造体の値が作成されます。そしてこの値がLeanの内部テーブルに追加され、リクエストに応じてインスタンスを見つけることができるようになります。この結果、型クラスはほかの型クラスを継承することができます。

型クラスの継承は構造体のそれとまったく同じ言語機能を使用するため、型クラスの継承は多重継承、親の型のメソッドのデフォルト実装、菱形の自動的な折り畳みなどの構造体継承のすべての機能をサポートしています。これは、Java・C#・Kotlinのような言語で多重インターフェース継承が有用であることと多くの同じような状況で有用です。型クラスの継承階層を注意深く設計することで、プログラマは両方からいいとこ取りをすることができます：すなわち、独立に実装可能な抽象化をきめ細やかに行うこと、そしてより広く一般的な抽象化から特定の抽象化を自動的に構築することです。
