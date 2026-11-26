module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.DependentTypes.Pitfalls"

#doc (Manual) "依存型プログラミングの落とし穴" =>
%%%
tag := "dependent-type-pitfalls"
file := "Pitfalls-of-Programming-with-Dependent-Types"
%%%

依存型の柔軟性によって、より便利なプログラムが型チェッカに受理されるようになります。というのも、この型の言語は表現力の乏しい型システムでは記述できないようなものについて記述するのに十分な表現力を備えているからです。同時に、依存型は非常にきめ細やかな仕様を表現できるため、バグを含むプログラムについて通常の型システムよりも多くのものが型チェッカで拒否されるようになります。このパワーには代償が伴います。

{anchorName Row (module:=Examples.DependentTypes.DB)}`Row` のような型を返す関数の内部と、その関数が生成する型との間の密結合などはより大きな困難の一例です：関数のインタフェースと実装の区別は関数が型の中で使われると崩れ始めます。通常、関数の型シグネチャや入出力の動作を変更しない限り、すべてのリファクタリングが有効です。クライアントコードを壊すことなく、関数はより効率的なアルゴリズムやデータ構造を使用するように書き換え、バグを修正し、ソースコードの明瞭性を向上させることができます。しかし、関数が型の中で使用されると、関数の実装内部は型の一部となり、したがって他のプログラムへの_インタフェース_の一部となります。

例として、以下の2つの {anchorName plusL}`Nat` の加算の実装を見てみましょう。{anchorName plusL}`Nat.plusL` は最初の引数に対して再帰的です：

```anchor plusL
def Nat.plusL : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => plusL n k + 1
```
一方、{anchorName plusR}`Nat.plusR` は第2引数に対して再帰的です：

```anchor plusR
def Nat.plusR : Nat → Nat → Nat
  | n, 0 => n
  | n, k + 1 => plusR n k + 1
```
足し算の実装はどちらもベースの数学的なコンセプトに忠実であるため、同じ引数が与えられた時に同じ結果を返します。

しかし、これら2つの実装は型の中で用いられると全く異なるインタフェースを示します。例として、2つの {anchorName appendL}`Vect` を連結する関数を考えてみましょう。この関数は引数の長さの和を長さとした {anchorName appendL}`Vect` を返す必要があります。{anchorName appendL}`Vect` は基本的に {anchorName moreNames}`List` により情報をもった型を加えたものであるので、この関数を {anchorName moreNames}`List.append` と同じように最初の引数に対してパターンマッチと再帰を行うように記述することは理にかなっているでしょう。型シグネチャとプレースホルダを指す最初のパターンマッチから始めると、2つのメッセージが得られます。
```anchor appendL1
def appendL : Vect α n → Vect α k → Vect α (n.plusL k)
  | .nil, ys => _
  | .cons x xs, ys => _
```
{anchorName moreNames}`nil` のケースにある最初のメッセージは、プレースホルダが {lit}`plusL 0 k` の長さを持つ {anchorName appendL}`Vect` で置き換えられるべきであるということを述べています：
```anchorError appendL1
don't know how to synthesize placeholder
context:
α : Type u_1
n k : Nat
ys : Vect α k
⊢ Vect α (Nat.plusL 0 k)
```
{anchorName moreNames}`cons` のケースにある2番目のメッセージでは、プレースホルダは長さ {lit}`plusL (n✝ + 1) k` の {anchorName appendL}`Vect` で置き換えられるべきであることを述べています：
```anchorError appendL2
don't know how to synthesize placeholder
context:
α : Type u_1
n k n✝ : Nat
x : α
xs : Vect α n✝
ys : Vect α k
⊢ Vect α ((n✝ + 1).plusL k)
```
{lit}`n` の後にある_ダガー_と呼ばれる記号はLeanが内部的に考案した名前を示すために使用されます。コンストラクタ {anchorName moreNames}`cons` の添字は {anchorTerm Vect (module:=Examples.DependentTypes)}`n + 1` であり {anchorName appendL1}`Vect` の後続のリストの長さが {anchorTerm Vect (module:=Examples.DependentTypes)}`n` であることから、裏では最初の {anchorName appendL}`Vect` に対して暗黙的に行われたパターンマッチによって、最初の {anchorName plusL}`Nat` の値が絞り込まれます。ここで、{lit}`n✝` は引数 {anchorName appendL1}`n` より1つ小さい {anchorName moreNames}`Nat` を表します。

# 定義上の同値
%%%
tag := "definitional-equality"
%%%

In the definition of {anchorName appendL3}`plusL`, there is a pattern case {anchorTerm plusL}`0, k => k`.
This applies in the length used in the first placeholder, so another way to write the underscore's type {anchorTerm moreNames}`Vect α (Nat.plusL 0 k)` is {anchorTerm moreNames}`Vect α k`.
Similarly, {anchorName plusL}`plusL` contains a pattern case {anchorTerm plusL}`n + 1, k => plusL n k + 1`.
This means that the type of the second underscore can be equivalently written {lit}`Vect α (plusL n✝ k + 1)`.

裏で何が行われているかを明らかにするために、まず最初に {anchorName plusL}`Nat` の引数を明示的に記述します。これによってプログラム中で今や名前が明示的に書かれることになるため、ダガーのないエラーメッセージが得られます：
```anchor appendL3
def appendL : (n k : Nat) → Vect α n → Vect α k → Vect α (n.plusL k)
  | 0, k, .nil, ys => _
  | n + 1, k, .cons x xs, ys => _
```
```anchorError appendL3
don't know how to synthesize placeholder
context:
α : Type u_1
k : Nat
ys : Vect α k
⊢ Vect α (Nat.plusL 0 k)
```
```anchorError appendL4
don't know how to synthesize placeholder
context:
α : Type u_1
n k : Nat
x : α
xs : Vect α n
ys : Vect α k
⊢ Vect α ((n + 1).plusL k)
```
アンダースコアに簡略化された型の注釈を付けても型エラーは発生しません。これはプログラム内で書かれた型がLeanが自力で見つけたものと等価であることを意味します：
```anchor appendL5
def appendL : (n k : Nat) → Vect α n → Vect α k → Vect α (n.plusL k)
  | 0, k, .nil, ys => (_ : Vect α k)
  | n + 1, k, .cons x xs, ys => (_ : Vect α (n.plusL k + 1))
```
```anchorError appendL5
don't know how to synthesize placeholder
context:
α : Type u_1
k : Nat
ys : Vect α k
⊢ Vect α k
```
```anchorError appendL6
don't know how to synthesize placeholder
context:
α : Type u_1
n k : Nat
x : α
xs : Vect α n
ys : Vect α k
⊢ Vect α (n.plusL k + 1)
```

最初のケースは {anchorTerm appendL5}`Vect α k` を要求し、{anchorName appendL5}`ys` はその型を持ちます。これは空リストを他のリストに追加するとそのリストが返されることと対になっています。最初のアンダースコアの代わりに {anchorName appendL7}`ys` を使って型を絞り込むと、プログラム中にまだ埋められていないアンダースコアは残り1つとなります：
```anchor appendL7
def appendL : (n k : Nat) → Vect α n → Vect α k → Vect α (n.plusL k)
  | 0, k, .nil, ys => ys
  | n + 1, k, .cons x xs, ys => (_ : Vect α (n.plusL k + 1))
```
```anchorError appendL7
don't know how to synthesize placeholder
context:
α : Type u_1
n k : Nat
x : α
xs : Vect α n
ys : Vect α k
⊢ Vect α (n.plusL k + 1)
```

ここで非常に重要なことが起こりました。Leanが {anchorTerm moreNames}`Vect α (Nat.plusL 0 k)` を期待したコンテキストで {anchorTerm moreNames}`Vect α k` を受け取ったのです。しかし、{anchorName plusL}`Nat.plusL` は {kw}`abbrev` ではないため、型チェック中に実行されるべくもないと思われるかもしれません。つまり何か別のことが起こっています。

何が起こっているかを理解する鍵となるのは、Leanが型チェックをする際に行うことはただ {kw}`abbrev` を展開するだけではないということです。それだけでなく、片方の型の任意の式がもう片方の型を期待するコンテキストで使われているような2つの型が等しいかどうかのチェックをしながら計算を行うこともできます。この性質は_定義上の同値_（definitional equality）と呼ばれ、とらえがたいものです。

当たり前ですが、同じように書かれた2つの型は定義上同値です。例えば、{anchorName moreNames}`Nat` は {anchorName moreNames}`Nat` と、{anchorTerm moreNames}`List String` は {anchorTerm moreNames}`List String` と等しいと見なされるべきです。異なるデータ型から構築された任意の2つの具体的な型は等しくありません。そのため {anchorTerm moreNames}`List Nat` は {anchorName moreNames}`Int` と等しくありません。さらに、内部的な名前の変更だけが異なる型は等しいです。そのため、{anchorTerm moreNames}`(n : Nat) → Vect String n` は {anchorTerm moreNames}`(k : Nat) → Vect String k` と同じです。型は通常のデータを含むことができるため、定義上の同値はデータが等しい場合についても記述しなければなりません。同じコンストラクタの使用は等しいです。そのため、{anchorTerm moreNames}`0` は {anchorTerm moreNames}`0` と、{anchorTerm moreNames}`[5, 3, 1]` は {anchorTerm moreNames}`[5, 3, 1]` と等しくなります。

しかし、型に含まれるのは型に含まれるのは関数の矢印、データ型、コンストラクタだけではありません。型には_変数_と_関数_も含まれます。変数の定義上の同値は比較的シンプルです：各変数は自分自身と等しくなります。そのため {anchorTerm moreNames}`(n k : Nat) → Vect Int n` は {anchorTerm moreNames}`(n k : Nat) → Vect Int k` と定義上等しくありません。一方で関数はもっと複雑です。数学では2つの関数が入力と出力の挙動が同じであるときに等しいと見なしますが、それをチェックする効率的なアルゴリズムは無いため、Leanでは定義上同値なボディを持つ {kw}`fun` 式を持つ関数は定義上同値であると見なします。言い換えると、2つの関数が定義上同値であるためには_同じアルゴリズム_を使い、_同じ補助関数_を呼ばなければなりません。これは通常あまり役に立たないため、関数の定義上の同値は2つの型に全く同じ定義関数が存在する場合に使用されることがほとんどです。

関数が型の中で_呼ばれた_場合、定義上の同値のチェックによって関数呼び出しの簡約が発火される場合があります。型 {anchorTerm moreNames}`Vect String (1 + 4)` は、{anchorTerm moreNames}`1 + 4` が {anchorTerm moreNames}`3 + 2` と定義上等しいため、型 {anchorTerm moreNames}`Vect String (3 + 2)` と定義上等しいです。これらの等価性をチェックするには、どちらも {anchorTerm moreNames}`5` に簡約され、コンストラクタのルールが5回使われることで確認できます。データに適用された関数の定義上の同値は、まずそれらがすでに同じであるかのチェックを行います。つまるところ、{anchorTerm moreNames}`["a", "b"] ++ ["c"]` が {anchorTerm moreNames}`["a", "b"] ++ ["c"]` と等しいことのチェックのために簡約する必要はないわけです。等しくなかった場合、関数が呼ばれ、得られた値で置き換えられ、その値がチェックされます。

全ての関数の引数が具体的なデータというわけではありません。例えば、型の中には {anchorName moreNames}`zero` と {anchorName moreNames}`succ` コンストラクタのどちらからも生成されていない {anchorName moreNames}`Nat` が含まれることがあります。型 {anchorTerm moreFun}`(n : Nat) → Vect String n` の中で、変数 {anchorName moreFun}`n` は {anchorName moreFun}`Nat` ですが、この関数が呼ばれるまではこれが_どっちの_ {anchorName moreFun}`Nat` であるか知ることは不可能です。実際、この関数はまず {anchorTerm moreNames}`0` で呼び、その後で {anchorTerm moreNames}`17` を、それから {anchorTerm moreNames}`33` で呼び出されるかもしれません。{anchorName appendL}`appendL` の定義で見たように、{anchorName moreFun}`Nat` 型の変数も {anchorName appendL}`plusL` のような関数に渡すことができます。実際、型 {anchorTerm moreFun}`(n : Nat) → Vect String n` は {anchorTerm moreNames}`(n : Nat) → Vect String (Nat.plusL 0 n)` と定義上等しくなります。

{anchorName againFun}`n` と {anchorTerm againFun}`Nat.plusL 0 n` が定義上同値である理由は、{anchorName plusL}`plusL` のパターンマッチがその_最初の_引数を調べるからです。これは問題です：0は足し算の左右どちらともの単位元であるべきであるにもかかわらず、{anchorTerm moreFun}`(n : Nat) → Vect String n` は {anchorTerm stuckFun}`(n : Nat) → Vect String (Nat.plusL n 0)` と定義上同値_ではない_からです。これはパターンマッチが変数に遭遇したことで行き詰ってしまうことで発生します。{anchorName stuckFun}`n` の実際の値がわかるまで、{anchorTerm stuckFun}`Nat.plusL n 0` のどのケースを選択すべきか知るすべはありません。

同じ問題がクエリの例での {anchorName Row (module:=Examples.DependentTypes.DB)}`Row` 関数でも発生します。{anchorName RowStuck (module:=Examples.DependentTypes.DB)}`Row` の定義が中身が1つのリストと最低でも2つ以上要素を持つリストを分けているため、型 {anchorTerm RowStuck (module:=Examples.DependentTypes.DB)}`Row (c :: cs)` はどのデータ型にも簡約することができません。つまり、具体的な {anchorName moreNames}`List` コンストラクタに対して変数 {anchorName RowStuck (module:=Examples.DependentTypes.DB)}`cs` をマッチさせようとすると詰まってしまいます。これが {anchorName RowStuck (module:=Examples.DependentTypes.DB)}`Row` を分解したり構成したりするほとんどすべての関数が {anchorName RowStuck (module:=Examples.DependentTypes.DB)}`Row` の3つのケースと同じようにマッチさせる必要がある理由です：これを解消すると、パターンマッチにもコンストラクタにも使える具体的な型が見えてきます。

{anchorName appendL8}`appendL` の欠落しているケースでは {lit}`Vect α (Nat.plusL n k + 1)` が必要になります。この添字での {lit}`+ 1` によって次のステップで {anchorName consNotLengthN (module:=Examples.DependentTypes)}`Vect.cons` を使うことが示唆されます：
```anchor appendL8
def appendL : (n k : Nat) → Vect α n → Vect α k → Vect α (n.plusL k)
  | 0, k, .nil, ys => ys
  | n + 1, k, .cons x xs, ys => .cons x (_ : Vect α (n.plusL k))
```
```anchorError appendL8
don't know how to synthesize placeholder
context:
α : Type u_1
n k : Nat
x : α
xs : Vect α n
ys : Vect α k
⊢ Vect α (n.plusL k)
```
{anchorName appendL9}`appendL` を再帰的に呼び出すことで、目的の長さの {anchorName appendL9}`Vect` を構築することができます：

```anchor appendL9
def appendL : (n k : Nat) → Vect α n → Vect α k → Vect α (n.plusL k)
  | 0, k, .nil, ys => ys
  | n + 1, k, .cons x xs, ys => .cons x (appendL n k xs ys)
```
これでプログラムが完成したので、{anchorName appendL9}`n` と {anchorName appendL9}`k` への明示的なマッチを削除することで読みやすく、関数も呼び出しやすくなります：

```anchor appendL
def appendL : Vect α n → Vect α k → Vect α (n.plusL k)
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (appendL xs ys)
```

定義上の同値を使った型の比較は関数定義の内部を含め、定義上同値なものに関連するすべてのものが、依存型と添字族を使うプログラムの_インタフェース_の一部になるということを意味します。型の中に関数の内部を公開するということは、その公開されたプログラムをリファクタリングすることでそれを使用するプログラムが型チェックをしなくなってしまう可能性があるということです。特に、{anchorName appendL}`plusL` が {anchorName appendL}`appendL` の型に使われているということは、{anchorName appendL}`plusL` の定義を {anchorName plusR}`plusR` と同等な他の定義に置き換えることができないということを意味します。

# 足し算での行き詰まり
%%%
tag := "stuck-addition"
%%%

appendを {anchorName appendR}`plusR` で代わりに定義するとどうなるでしょうか？同じように始めると、それぞれのケースで長さとプレースホルダのアンダースコアが明示され、次のような有益なエラーメッセージが表示されます：
```anchor appendR1
def appendR : (n k : Nat) → Vect α n → Vect α k → Vect α (n.plusR k)
  | 0, k, .nil, ys => _
  | n + 1, k, .cons x xs, ys => _
```
```anchorError appendR1
don't know how to synthesize placeholder
context:
α : Type u_1
k : Nat
ys : Vect α k
⊢ Vect α (Nat.plusR 0 k)
```
```anchorError appendR2
don't know how to synthesize placeholder
context:
α : Type u_1
n k : Nat
x : α
xs : Vect α n
ys : Vect α k
⊢ Vect α ((n + 1).plusR k)
```
しかし、最初のプレースホルダを囲んで {anchorTerm appendR3}`Vect α k` の型注釈を付けようとすると、型の不一致エラーとなります：
```anchor appendR3
def appendR : (n k : Nat) → Vect α n → Vect α k → Vect α (n.plusR k)
  | 0, k, .nil, ys => (_ : Vect α k)
  | n + 1, k, .cons x xs, ys => _
```
```anchorError appendR3
Type mismatch
  ?m.11
has type
  Vect α k
but is expected to have type
  Vect α (Nat.plusR 0 k)
```
This error is pointing out that {anchorTerm plusRinfo}`Nat.plusR 0 k` and {anchorName plusRinfo}`k` are _not_ definitionally equal.

:::paragraph
これは {anchorName plusR}`plusR` が次のような定義を持っているためです：

```anchor plusR
def Nat.plusR : Nat → Nat → Nat
  | n, 0 => n
  | n, k + 1 => plusR n k + 1
```
Its pattern matching occurs on the _second_ argument, not the first argument, which means that the presence of the variable {anchorName plusRinfo}`k` in that position prevents it from reducing.
{anchorName plusRinfo}`Nat.add` in Lean's standard library is equivalent to {anchorName plusRinfo}`plusR`, not {anchorName plusRinfo}`plusL`, so attempting to use it in this definition results in precisely the same difficulties:
```anchor appendR4
def appendR : (n k : Nat) → Vect α n → Vect α k → Vect α (n + k)
  | 0, k, .nil, ys => (_ : Vect α k)
  | n + 1, k, .cons x xs, ys => _
```
```anchorError appendR4
Type mismatch
  ?m.15
has type
  Vect α k
but is expected to have type
  Vect α (0 + k)
```

足し算は変数に_つまって_しまいます。これを解消するには、{ref "equality-and-ordering"}[命題の同値] を使用します。
:::

# 命題の同値
%%%
tag := "propositional-equality"
%%%

命題の同値は2つの式が等しいという数学的な文です。定義上の同値はLeanが必要な時に自動的にチェックする一種の曖昧な事実ですが、命題の同値の記述には明示的な証明が必要です。一度命題の同値が証明されると、プログラム内でそれを使って型を修正し、等式を片方の辺を他方のもので置き換えることができ、型チェッカの詰まりを解消できます。

定義上の同値がこのように限定されている理由は、アルゴリズムによるチェックを可能にするためです。命題の同値はより機能が豊かですが、証明と称されるものが実際に証明であることを検証できたとしても、コンピュータは一般的に2つの式が命題的に等しいかどうかをチェックすることができません。定義上の同値と命題の同値の断絶は人間と機械の間の分業を表現しています：退屈極まりない等式は定義上の同値の一部として自動的にチェックされ、人間の頭脳は命題の同値で利用される興味深い問題に向けることができます。同様に、定義上の同値は型チェッカによって自動的に呼び出されますが、命題の同値は明確に呼びかけなければなりません。


In {ref "props-proofs-indexing"}[Propositions, Proofs, and Indexing], some equality statements are proved using {tactic}`decide`.
All of these equality statements are ones in which the propositional equality is in fact already a definitional equality.
Typically, statements of propositional equality are proved by first getting them into a form where they are either definitional or close enough to existing proved equalities, and then using tools like {tactic}`decide` or {tactic}`simp` to take care of the simplified cases.
The {tactic}`simp` tactic is quite powerful: behind the scenes, it uses a number of fast, automated tools to construct a proof.
A simpler tactic called {kw}`rfl` specifically uses definitional equality to prove propositional equality.
The name {kw}`rfl` is short for _reflexivity_, which is the property of equality that states that everything equals itself.

{anchorName appendR}`appendR` の詰まりを解消するには、{anchorTerm plusR_zero_left1}`k = Nat.plusR 0 k` という証明が必要ですが、これは {anchorName plusR}`plusR` が第2引数の変数に着目しているため定義上の同値ではないのでした。これを計算させるためには {anchorName plusR_zero_left1}`k` を具体的なコンストラクタにしなければなりません。これはパターンマッチの仕事です。

:::paragraph
特に、{anchorName plusR_zero_left1}`k` は_任意の_ {anchorName plusR_zero_left1}`Nat` でありうるので、このタスクは_任意の_ {anchorName plusR_zero_left1}`k` に対して {anchorTerm plusR_zero_left1}`k = Nat.plusR 0 k` であるという根拠を返す関数を必要とします。これは {anchorTerm plusR_zero_left1}`(k : Nat) → k = Nat.plusR 0 k` という型を持つ同値の証明を返す関数でなければなりません。一番初めのパターンとプレースホルダから始めると、次のようなメッセージが返ってきます：
```anchor plusR_zero_left1
def plusR_zero_left : (k : Nat) → k = Nat.plusR 0 k
  | 0 => _
  | k + 1 => _
```
```anchorError plusR_zero_left1
don't know how to synthesize placeholder
context:
⊢ 0 = Nat.plusR 0 0
```
```anchorError plusR_zero_left2
don't know how to synthesize placeholder
context:
k : Nat
⊢ k + 1 = Nat.plusR 0 (k + 1)
```
パターンマッチによって {anchorName plusR_zero_left1}`k` を {anchorTerm plusR_zero_left1}`0` に絞り込むと、最初のプレースホルダは定義上成立する文の根拠となります。{kw}`rfl` タクティクはこれを処理し、残るは2番目のプレースホルダのみとなります：
```anchor plusR_zero_left3
def plusR_zero_left : (k : Nat) → k = Nat.plusR 0 k
  | 0 => by rfl
  | k + 1 => _
```
:::

The second placeholder is a bit trickier.
The expression {anchorTerm plusRStep}`Nat.plusR 0 k + 1` is definitionally equal to {anchorTerm plusRStep}`Nat.plusR 0 (k + 1)`.
This means that the goal could also be written {anchorTerm plusR_zero_left4}`k + 1 = Nat.plusR 0 k + 1`:
```anchor plusR_zero_left4
def plusR_zero_left : (k : Nat) → k = Nat.plusR 0 k
  | 0 => by rfl
  | k + 1 => (_ : k + 1 = Nat.plusR 0 k + 1)
```
```anchorError plusR_zero_left4
don't know how to synthesize placeholder
context:
k : Nat
⊢ k + 1 = Nat.plusR 0 k + 1
```

:::paragraph
文の等式の両側にある {anchorTerm plusR_zero_left4}`+ 1` の下には関数自体が返す別のインスタンスがあります。言い換えれば、{anchorName plusR_zero_left4}`k` に対する再帰呼び出しは {anchorTerm plusR_zero_left4}`k = Nat.plusR 0 k` という根拠を返すことになります。等式は関数の引数に適用されなければ等式になりません。つまり {anchorTerm congr}`x = y` ならば {anchorTerm congr}`f x = f y` となります。標準ライブラリには関数 {anchorName congr}`congrArg` があり、関数と同値の証明を受け取り、等号の両辺に関数を適用した新しい証明を返します。今回の場合、関数は {anchorTerm plusR_zero_left_done}`(· + 1)` です：

```anchor plusR_zero_left_done
def plusR_zero_left : (k : Nat) → k = Nat.plusR 0 k
  | 0 => by rfl
  | k + 1 =>
    congrArg (· + 1) (plusR_zero_left k)
```
:::

:::paragraph
Because this is really a proof of a proposition, it should be declared as a {kw}`theorem`:

```anchor plusR_zero_left_thm
theorem plusR_zero_left : (k : Nat) → k = Nat.plusR 0 k
  | 0 => by rfl
  | k + 1 =>
    congrArg (· + 1) (plusR_zero_left k)
```
:::

Propositional equalities can be deployed in a program using the rightward triangle operator {anchorTerm appendRsubst}`▸`.
Given an equality proof as its first argument and some other expression as its second, this operator replaces instances of one side of the equality with the other side of the equality in the second argument's type.
In other words, the following definition contains no type errors:
```anchor appendRsubst
def appendR : (n k : Nat) → Vect α n → Vect α k → Vect α (n.plusR k)
  | 0, k, .nil, ys => plusR_zero_left k ▸ (_ : Vect α k)
  | n + 1, k, .cons x xs, ys => _
```
最初のプレースホルダは以下の型が期待されています：
```anchorError appendRsubst
don't know how to synthesize placeholder
context:
α : Type u_1
k : Nat
ys : Vect α k
⊢ Vect α k
```
これは {anchorName appendR5}`ys` で埋めることができます：
```anchor appendR5
def appendR : (n k : Nat) → Vect α n → Vect α k → Vect α (n.plusR k)
  | 0, k, .nil, ys => plusR_zero_left k ▸ ys
  | n + 1, k, .cons x xs, ys => _
```

残りのプレースホルダを埋めるには、別の加算についてのインスタンスでの詰まりを解消する必要があります：
```anchorError appendR5
don't know how to synthesize placeholder
context:
α : Type u_1
n k : Nat
x : α
xs : Vect α n
ys : Vect α k
⊢ Vect α ((n + 1).plusR k)
```
ここで、証明すべき文は {anchorTerm plusR_succ_left}`Nat.plusR (n + 1) k = Nat.plusR n k + 1` です。これは {anchorTerm appendRsubst}`▸` を使うことで {anchorTerm appendRsubst}`+ 1` を先頭に抜き出し、これによって {anchorName Vect}`cons` のインデックスと一致させることができます。

The proof is a recursive function that pattern matches on the second argument to {anchorName appendR}`plusR`, namely {anchorName appendR5}`k`.
This is because {anchorName appendR5}`plusR` itself pattern matches on its second argument, so the proof can “unstick” it through pattern matching, exposing the computational behavior.
The skeleton of the proof is very similar to that of {anchorName appendR}`plusR_zero_left`:
```anchor plusR_succ_left_0
theorem plusR_succ_left (n : Nat) :
    (k : Nat) → Nat.plusR (n + 1) k = Nat.plusR n k + 1
  | 0 => by rfl
  | k + 1 => _
```

残ったケースの型は {anchorTerm congr}`Nat.plusR (n + 1) k + 1 = Nat.plusR n (k + 1) + 1` と定義上同値であるため、{anchorName plusR_zero_left_thm}`plusR_zero_left` と同様に {anchorName congr}`congrArg` で解くことができます：
```anchorError plusR_succ_left_2
don't know how to synthesize placeholder
context:
n k : Nat
⊢ (n + 1).plusR (k + 1) = n.plusR (k + 1) + 1
```
これによって証明が完成します：

```anchor plusR_succ_left
theorem plusR_succ_left (n : Nat) :
    (k : Nat) → Nat.plusR (n + 1) k = Nat.plusR n k + 1
  | 0 => by rfl
  | k + 1 => congrArg (· + 1) (plusR_succ_left n k)
```

完成した証明は {anchorName appendR}`appendR` の2番目のケースの詰まりを解くことに使うことができます：

```anchor appendR
def appendR : (n k : Nat) → Vect α n → Vect α k → Vect α (n.plusR k)
  | 0, k, .nil, ys =>
    plusR_zero_left k ▸ ys
  | n + 1, k, .cons x xs, ys =>
    plusR_succ_left n k ▸ .cons x (appendR n k xs ys)
```
再び {anchorName appendR}`appendR` の長さの引数を暗黙にすると、証明の中で要求されていた明示的な名前がなくなります。しかし、これらの型をマッチさせるための値はほかにありえないため、Leanの型チェッカは裏で自動的にそれらを埋めるための情報を十分に持っています：

```anchor appendRImpl
def appendR : Vect α n → Vect α k → Vect α (n.plusR k)
  | .nil, ys => plusR_zero_left _ ▸ ys
  | .cons x xs, ys => plusR_succ_left _ _ ▸ .cons x (appendR xs ys)
```

# 長所と短所
%%%
tag := "dependent-types-pros-and-cons"
%%%

Indexed families have an important property: pattern matching on them affects definitional equality.
For example, in the {anchorName Vect}`nil` case in a {kw}`match` expression on a {anchorTerm Vect}`Vect`, the length simply _becomes_ {anchorTerm moreNames}`0`.
Definitional equality can be very convenient, because it is always active and does not need to be invoked explicitly.

しかし、依存型とパターンマッチによる定義上の同値の使用にはソフトウェア工学的に重大な欠点があります。まず第一に、関数は型の中で使用する用として特別に書かなければならず、型の中で便利に使用される関数では最も効率的なアルゴリズムを使用していない可能性があります。一度型の中で関数が使用されて公開されると、その実装はインタフェースの一部となり、将来のリファクタリングが困難になります。第二に、定義上の同値は時間がかかることがあります。2つの式が定義上同値であるかどうかをチェックするよう求められた時で問題の関数が複雑で抽象化のレイヤーが多い場合、Leanは大量のコードを実行する必要がある可能性が発生します。第三に、定義上の同値が失敗した時に得られるエラーメッセージは関数の内部的な用語で表現されるため、いつでも理解しやすいとは限りません。エラーメッセージに含まれる式の出所を理解するのは必ずしも容易ではありません。最後に、添字族と依存型関数のあつまりに自明でない不変量をエンコードすることはしばしば脆弱になります。関数の簡約についての挙動の公開によって便利な定義上の同値を提供しないことが判明した際に、システムの初期の定義を変更しなければならないことがよくあります。別の方法として、等式の証明の要求をプログラムにちりばめることもできますが、これは非常に扱いにくくなる可能性があります。

慣用的なLeanのコードでは、添字族はあまり使われません。その代わりに、部分型と明示的な命題を使用して重要な不変性を強制することが一般的です。このアプローチでは明示的な証明が多く、定義上の同値に訴えることはほとんどありません。対話型の定理証明器にふさわしく、Leanは明示的な証明を便利にするように設計されています。一般的に、ほとんどの場合においてこのアプローチが望ましいです。

しかし、データ型の添字族を理解することは重要です。{anchorName plusR_zero_left_thm}`plusR_zero_left` や {anchorName plusR_succ_left}`plusR_succ_left` などの再帰関数は、実は_数学的帰納法による証明_（proofs by mathematical induction）です。再帰の基本ケースは帰納法の基本ケースに対応し、再帰呼び出しは帰納法の仮定に訴えることを表しています。より一般的には、Leanにおける新しい命題はしばしば帰納的な根拠の型として定義され、これらの帰納型は通常は添字を持ちます。定理を証明するプロセスはこの節の証明と同じようなプロセスで、実際にはこれらの型を持つ式を裏で構築しています。また、添字を持つデータ型はまさにその仕事に適したツールであることもあります。添字付きのデータ型の使い方を熟知することは、どのような場合に添字付きのデータ型を使うべきか知るための重要な要素です。



# 演習問題
%%%
tag := "dependent-type-pitfalls-exercises"
%%%

 * Using a recursive function in the style of {anchorName plusR_succ_left}`plusR_succ_left`, prove that for all {anchorName moreNames}`Nat`s {anchorName exercises}`n` and {anchorName exercises}`k`, {anchorTerm exercises}`n.plusR k = n + k`.
 * Write a function on {anchorName moreNames}`Vect` for which {anchorName plusR}`plusR` is more natural than {anchorName plusL}`plusL`, where {anchorName plusL}`plusL` would require proofs to be used in the definition.
