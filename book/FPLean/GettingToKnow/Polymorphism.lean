module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

example_module Examples.Intro

set_option verso.exampleProject "../examples"

set_option verso.exampleModule "Examples.Intro"

#doc (Manual) "多相性" =>
%%%
tag := "polymorphism"
file := "Polymorphism"
%%%

ほとんどの言語と同じように、Leanの型も引数を取ることができます。例えば、{anchorTerm fragments}`List Nat` 型は自然数のリストを意味し、{anchorTerm fragments}`List String` 型は文字列のリストを、{anchorTerm fragments}`List (List Point)` 型は点のリストのリストを意味します。これはC#やJavaのような言語における型の書き方である {CSharp}`List<Nat>` 、{CSharp}`List<String>` 、{CSharp}`List<List<Point>>` に非常に似ています。Leanが関数に引数を渡すときにスペースを使うように、型に引数を渡すときにもスペースを使います。

関数型プログラミングでは、_多相性_（polymorphism）という用語は通常、引数に型をとるデータ型や定義を指します。これはスーパークラスのふるまいをオーバーライドするサブクラスのことを多相性とするオブジェクト指向プログラミングのコミュニティとは異なる点です。本書では、「多相性」は常に最初の意味を指します。これらの型引数はデータ型や定義で使用することができ、引数の名前をほかの型に置き換えることで、同じデータ型や定義を任意の型で使用できるようになります。

:::paragraph
{anchorName Point}`Point` 構造体は {anchorName Point}`x` と {anchorName Point}`y` フィールドの両方が {anchorName Point}`Float` 型である必要があります。しかし、点は各座標の表現に特化している必要はありません。{anchorName Point}`Point` の多相バージョン {anchorName PPoint}`PPoint` は、型を引数として受け取り、その型を両方のフィールドに使用することができます：

```anchor PPoint
structure PPoint (α : Type) where
  x : α
  y : α
```

:::

関数定義の引数が定義された関数名の直後に書かれるように、構造体の引数も構造体名の直後に書かれます。引数自体から示唆される具体的な名前がない場合には、Lean の型引数名にはギリシャ文字を使うのが通例です。型 {anchorTerm PPoint}`Type` はほかの型を記述する型であるため、{anchorName Nat}`Nat` や {anchorTerm fragments}`List String` 、{anchorTerm fragments}`PPoint Int` はすべて {anchorTerm PPoint}`Type` 型を持ちます。

:::paragraph
{anchorName fragments}`List` 型のように、{anchorName PPoint}`PPoint` も引数に特定の型を指定することで使用できます：

```anchor natPoint
def natOrigin : PPoint Nat :=
  { x := Nat.zero, y := Nat.zero }
```

この例では、両方のフィールドが {anchorName natPoint}`Nat` であることが期待されます。関数が引数の変数を引数の値に置き換えて呼び出されるのと同じように、{anchorName PPoint}`PPoint` に {anchorName fragments}`Nat` 型を引数として与えると、引数名 {anchorName PPoint}`α` が引数の型 {anchorName fragments}`Nat` に置き換えられることでフィールド {anchorName PPoint}`x` と {anchorName PPoint}`y` が {anchorName fragments}`Nat` 型を持つ構造体が生成されます。型はLeanでは普通の式であるため、（ {anchorName PPoint}`PPoint` 型のような）多相型に引数を渡すときに特別な構文は必要ありません。
:::

:::paragraph
定義は引数として型を取ることもでき、それによって多相なものになります。{anchorName replaceX}`replaceX` は {anchorName replaceX}`PPoint` の {anchorName replaceX}`x` フィールドを新しい値に置き換える関数です。{anchorName replaceX}`replaceX` が_任意の_多相な点で動作するようにするには、それ自身が多相でなければなりません。これは、最初の引数をポイントのフィールドの型とし、それ以降の引数は最初の引数の名前を参照することで実現されます。

```anchor replaceX
def replaceX (α : Type) (point : PPoint α) (newX : α) : PPoint α :=
  { point with x := newX }
```

言い換えると、引数 {anchorName replaceX}`point` と {anchorName replaceX}`newX` の型が {anchorName replaceX}`α` を参照している場合、それらは_最初の引数として提供されたいずれかの型_を参照していることになります。これは、関数の引数名が関数内に現れたときに、提供された値を参照する方法と似ています。
:::

:::paragraph

この事実は {anchorName replaceX}`replaceX` の型をチェックし、次に {anchorTerm replaceXNatOriginFiveT}`replaceX Nat` の型をチェックすることで確認できます。

```anchorTerm replaceXT
#check (replaceX)
```

```anchorInfo replaceXT
replaceX : (α : Type) → PPoint α → α → PPoint α
```

この関数型には最初の引数の_名前_が含まれ、その後に続く引数ではこの名前を参照します。関数適用の値が関数本体の引数名を提供された引数の値に置き換えることで導出されるのと同じように、関数適用の型は、引数名を関数の戻り値の型で与えられる値に置き換えることで導かれます。最初の引数に {anchorName replaceXNatT}`Nat` を指定すると、残りの型に含まれるすべての {anchorName replaceX}`α` が {anchorName replaceXNatT}`Nat` に置き換えられます：

```anchorTerm replaceXNatT
#check replaceX Nat
```

```anchorInfo replaceXNatT
replaceX Nat : PPoint Nat → Nat → PPoint Nat
```

残りの引数には明示的に名前が付けられていないため、引数が増えてもそれ以上の置換は起きません：

```anchorTerm replaceXNatOriginT
#check replaceX Nat natOrigin
```

```anchorInfo replaceXNatOriginT
replaceX Nat natOrigin : Nat → PPoint Nat
```

```anchorTerm replaceXNatOriginFiveT
#check replaceX Nat natOrigin 5
```

```anchorInfo replaceXNatOriginFiveT
replaceX Nat natOrigin 5 : PPoint Nat
```

:::

:::paragraph
関数適用の式全体の型が引数に型を渡すことによって決定されるという事実は、その式を評価する機能には関係がありません。

```anchorTerm replaceXNatOriginFiveV
#eval replaceX Nat natOrigin 5
```

```anchorInfo replaceXNatOriginFiveV
{ x := 5, y := 0 }
```

:::

:::paragraph
多相関数は名前付きの型引数を取り、その後の引数の型が当該の引数の名前を参照することで機能します。しかし、型引数について名前を付けられたことによる特別なことは何もありません。例えば正負の符号を表すデータ型が与えられたとします：

```anchor Sign
inductive Sign where
  | pos
  | neg
```

:::

:::paragraph
ここで引数が符号である関数を書くことができます。もし引数が正なら、この関数は {anchorName posOrNegThree}`Nat` を返し、負なら {anchorName posOrNegThree}`Int` を返します：

```anchor posOrNegThree
def posOrNegThree (s : Sign) :
    match s with | Sign.pos => Nat | Sign.neg => Int :=
  match s with
  | Sign.pos => (3 : Nat)
  | Sign.neg => (-3 : Int)
```

型は第一級であり、Leanの言語として通常のルールで計算することができるため、データ型に対するパターンマッチで計算することができます。Leanがこの関数をチェックするとき、関数本体の {kw}`match` 式がデータ型の {kw}`match` 式に対応することを利用して、{anchorName Sign}`pos` の場合は {anchorName posOrNegThree}`Nat` を、{anchorName Sign}`neg` の場合は {anchorName posOrNegThree}`Int` を期待される型にします。

:::

:::paragraph
{anchorName posOrNegThree}`posOrNegThree` を {anchorName Sign}`pos` に適用すると、関数本体と戻り値の型の両方の引数名 {anchorName posOrNegThree}`s` が {anchorName Sign}`pos` に置き換えられます。評価は式と型の両方で行われます：

```anchorEvalSteps posOrNegThreePos
(posOrNegThree Sign.pos :
 match Sign.pos with | Sign.pos => Nat | Sign.neg => Int)
===>
((match Sign.pos with
  | Sign.pos => (3 : Nat)
  | Sign.neg => (-3 : Int)) :
 match Sign.pos with | Sign.pos => Nat | Sign.neg => Int)
===>
((3 : Nat) : Nat)
===>
3
```

:::

# 連結リスト
%%%
tag := "linked-lists"
%%%

:::paragraph
Leanの標準ライブラリには、{anchorName fragments}`List` と呼ばれる標準的な連結リストのデータ型と、それをより便利に使うための特別な構文が含まれています。リストを記述するには角括弧を使います。例えば10未満の素数が格納されたリストは次のように書くことができます：

```anchor primesUnder10
def primesUnder10 : List Nat := [2, 3, 5, 7]
```

:::

:::paragraph
この裏側では、{anchorName List}`List` は帰納的データ型として次のような感じで定義されています：

```anchor List
inductive List (α : Type) where
  | nil : List α
  | cons : α → List α → List α
```

標準ライブラリでの実際の定義は、まだ発表されていない機能を使用しているため若干異なりますが、実質的には似たものになっています。この定義によると、{anchorName List}`List` は {anchorName PPoint}`PPoint` と同様に引数として型を1つ取ります。この型はリストに格納される要素の型です。コンストラクタによれば、{anchorTerm List}`List α` は {anchorName List}`nil` または {anchorName List}`cons` のどちらかで構築することができます。コンストラクタ {anchorName List}`nil` は空のリストを、コンストラクタ {anchorName List}`cons` は空でないリストを表します。{anchorName List}`cons` の第1引数はリストの先頭で、第2引数はその後ろに連なるリストです。$`n` 個の要素を含むリストには $`n` 個の {anchorName List}`cons` コンストラクタが含まれ、最後のコンストラクタの後ろには {anchorName List}`nil` が続きます。

:::

:::paragraph
{anchorName primesUnder10}`primesUnder10` の例は、{anchorName List}`List` のコンストラクタを直接使うことでより明示的に書くことができます。

```anchor explicitPrimesUnder10
def explicitPrimesUnder10 : List Nat :=
  List.cons 2 (List.cons 3 (List.cons 5 (List.cons 7 List.nil)))
```

これら2つの定義は完全に等価ですが、{anchorName explicitPrimesUnder10}`explicitPrimesUnder10` よりも {anchorName primesUnder10}`primesUnder10` の方がはるかに読みやすいでしょう。
:::

:::paragraph
{anchorName List}`List` を受け付けるような関数は {anchorName Nat}`Nat` を取る関数と同じように定義することができます。実際、連結リストは、各 {anchorName Nat}`succ` コンストラクタに余分なデータフィールドがぶら下がったような {anchorName Nat}`Nat` と考えることもできます。この観点からすると、リストの長さを計算することは、各 {anchorName List}`cons` を {anchorName Nat}`succ` に置き換え、最後の {anchorName List}`nil` を {anchorName Nat}`zero` に置き換える処理です。{anchorName replaceX}`replaceX` が点のフィールドの型を引数に取ったように、{anchorName length1EvalSummary}`length` はリストの要素の型を引数に取ります。例えば、リストに文字列が含まれている場合、最初の引数は {anchorName length1EvalSummary}`String` ：{anchorEvalStep length1EvalSummary 0}`length String ["Sourdough", "bread"]` です。これは次のように計算されます：

```anchorEvalSteps length1EvalSummary
length String ["Sourdough", "bread"]
===>
length String (List.cons "Sourdough" (List.cons "bread" List.nil))
===>
Nat.succ (length String (List.cons "bread" List.nil))
===>
Nat.succ (Nat.succ (length String List.nil))
===>
Nat.succ (Nat.succ Nat.zero)
===>
2
```

:::

:::paragraph

{anchorName length1}`length` の定義は多相的であり（リストの要素の型を引数にとるため）、また再帰的です（自分自身を参照するため）。一般的に、関数はデータの形に従います：再帰的なデータ型は再帰的な関数を導き、多相的なデータ型は多相的な関数を導きます。

```anchor length1
def length (α : Type) (xs : List α) : Nat :=
  match xs with
  | List.nil => Nat.zero
  | List.cons y ys => Nat.succ (length α ys)
```

:::

{lit}`xs` や {lit}`ys` といった名前は、未知の値のリストを表すために慣例的に使用されます。名前の中の {lit}`s` は複数形であることを示すため、「x s(エックスス)」や「y s(ワイス)」ではなく、「エクセズ(exes)」や「ワイズ(whys)」と発音されます。

:::paragraph
リスト上の関数を読みやすくするために、{anchorTerm length2}`[]` という括弧記法を使って {anchorName List}`nil` に対してパターンマッチを行うことができ、{anchorName List}`cons` の代わりに {anchorTerm length2}`::` という中置記法を使うことができます。

```anchor length2
def length (α : Type) (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | y :: ys => Nat.succ (length α ys)
```

:::

# 暗黙の引数
%%%
tag := "implicit-parameters"
%%%

:::paragraph
{anchorName replaceX}`replaceX` と {anchorName length1}`length` はどちらも使うにはややお役所的です、というのも型引数は一般的にその後の引数の値で一意に決まるからです。実際、たいていの言語では、コンパイラが型引数を自分で決定する完璧な能力を備えており、ユーザの助けが必要になることはまれです。これは Lean でも同様です。関数を定義するときに、丸括弧の代わりに波括弧で囲むことで引数を_暗黙的に_（implicit）宣言することができます。例えば、暗黙の型引数を持つバージョンの {anchorName replaceXImp}`replaceX` は次のようになります：

```anchor replaceXImp
def replaceX {α : Type} (point : PPoint α) (newX : α) : PPoint α :=
  { point with x := newX }
```

この関数は {anchorName replaceXImpNat}`natOrigin` に用いる際に {anchorName NatDoubleFour}`Nat` を明示的に渡すことなく使えます、なぜならLeanは後の引数から {anchorName replaceXImp}`α` の値を_推測_することができるからです：

```anchor replaceXImpNat
#eval replaceX natOrigin 5
```

```anchorInfo replaceXImpNat
{ x := 5, y := 0 }
```

:::

:::paragraph

同様に、{anchorName lengthImp}`length` も暗黙的に要素の型を取るように再定義できます：

```anchor lengthImp
def length {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | y :: ys => Nat.succ (length ys)
```

この {anchorName lengthImp}`length` 関数は {anchorName lengthImpPrimes}`primesUnder10` に直接適用できます：

```anchor lengthImpPrimes
#eval length primesUnder10
```

```anchorInfo lengthImpPrimes
4
```

:::

:::paragraph
標準ライブラリにて、この関数は {anchorName lengthExpNat}`List.length` と呼ばれています。つまり、構造体フィールドへのアクセスに使われるドット構文がリストの長さを求めるのにも使えるということです：

```anchor lengthDotPrimes
#eval primesUnder10.length
```

```anchorInfo lengthDotPrimes
4
```

:::

:::paragraph
C#やJavaなどにおいて時折、型引数を明示的に提供することを要求するように、Lean が暗黙の引数がなんであるか常にわかるとは限りません。このような場合、引数をその名前を使って指定することができます。例えば、{anchorName lengthExpNat}`List.length` を整数のリストに対してのみ動作するようにするには、{anchorTerm lengthExpNat}`α` に {anchorName lengthExpNat}`Int` を設定します：

```anchor lengthExpNat
#check List.length (α := Int)
```

```anchorInfo lengthExpNat
List.length : List Int → Nat
```

:::

# その他の組み込みのデータ型
%%%
tag := "more-built-in-types"
%%%

リストに加えて、Lean の標準ライブラリには、様々なコンテキストで使用できる構造や帰納的データ型が数多く含まれています。

## {lit}`Option`
%%%
tag := "Option"
%%%
すべてのリストに先頭の要素があるとは限りません。空のリストも存在します。データのコレクションに対する操作においては探しているものが見つけられないことが多々あります。例えば、リストの先頭の要素を見つける関数は、該当する要素を見つけられないかもしれません。そのため、先頭の要素がないことを知らせる方法が必要です。

多くの言語には、値がないことを表す {CSharp}`null` という値があります。既存の型に特別な {CSharp}`null` 値を持たせる代わりに、Leanでは {anchorName Option}`Option` と呼ばれる何かしらの型に値がないことを示すものを合わせた型が提供されています。例えば、nullを許容する {anchorName fragments}`Int` は {anchorTerm nullOne}`Option Int` で、nullを許容する文字列のリストは {anchorTerm fragments}`Option (List String)` 型で表現されます。nullの許容を表すために新しい型を導入するということは、型システムが {CSharp}`null` のチェックを忘れえないことを意味します。なぜなら {anchorTerm nullOne}`Option Int` は {anchorName nullOne}`Int` が期待されるコンテキストで使うことができないからです。

:::paragraph
{anchorName Option}`Option` には {anchorName Option}`some` と {anchorName Option}`none` という2つのコンストラクタがあり、それぞれベースとなる型の非null版とnull版を表します。非null版のコンストラクタ {anchorName Option}`some` にはベースとなる値が格納され、{anchorName Option}`none` には引数は渡されません：

```anchor Option
inductive Option (α : Type) : Type where
  | none : Option α
  | some (val : α) : Option α
```

:::

{anchorName Option}`Option` 型はC#やKotlinなどの言語のnullable型に非常に似ていますが、同じではありません。これらの言語では、ある型（例えば {CSharp}`Boolean`）が常にその型の実際の値（{CSharp}`true` と {CSharp}`false`）を参照するとします。その場合、{CSharp}`Boolean?` 型または {CSharp}`Nullable<Boolean>` 型は {CSharp}`null` 値を元の型に追加する形で許容します。それらの型システムにおいてこの型をなぞるのは非常に有用です。型チェッカやそのほかのツールはプログラマが {CSharp}`null` のチェックを忘れないようにするのに役立ちます。また、型シグネチャで明示的にnull許容性を記述しているAPIはそうでないAPIよりも有益です。しかし、これらのnull許容な型は Lean の {anchorName Option}`Option` とは非常に重要な点で異なります。{anchorTerm nullThree}`Option (Option Int)` は {anchorTerm nullOne}`none` か {anchorTerm nullTwo}`some none`、{anchorTerm nullThree}`some (some 360)` で構築できます。一方で、Kotlinでは {Kotlin}`T??` は {Kotlin}`T?` と同じものとして取り扱われます。この微妙な違いは実際にはほとんど関係ありませんが、時折問題になることがあります。

:::paragraph
リストの先頭の要素を探すには、もし存在するなら {anchorName headHuh}`List.head?` を使用します。はてなマークは名前の一部であり、C#やKotlinでnull可能な型を示すためにはてなマークを使用することとは無関係です。{anchorName headHuh}`List.head?` の定義では、リストの後続を表すためにアンダースコアが使われています。この場合、アンダースコアはあらゆるものにマッチしますが、マッチしたデータを参照する変数を導入することはできません。名前の代わりにアンダースコアを使うことで、読者に入力の一部が無視されることを明確に伝えることができます。

```anchor headHuh
def List.head? {α : Type} (xs : List α) : Option α :=
  match xs with
  | [] => none
  | y :: _ => some y
```

:::

Lean の命名規則として、失敗する可能性のある操作は接尾辞を付けてまとめて定義します。{anchorName Option}`Option` を返すものには {lit}`?`、無効な入力が渡されたらクラッシュするものには {lit}`!`、失敗するときにデフォルト値を返すものには {lit}`D` を使います。このパターンに従うと、{anchorName fragments}`List.head` は呼び出し元に対して、渡されたリストが空でないという数学的な根拠の提示を要求します。{anchorName fragments}`List.head?` は {anchorName Option}`Option` を返し、{anchorName fragments}`List.head!` は空のリストを渡されたときにプログラムをクラッシュさせます。{anchorName fragments}`List.headD` はリストが空の場合に返すデフォルト値を取ります。はてなマークとビックリマークは名前の一部であり、特別な構文ではありません。このように Lean の命名規則は多くの言語に比べて自由です。

:::paragraph

{anchorName fragments}`head?` は {lit}`List` 名前空間で定義されているため、アクセサ記法を使うことができます：

```anchor headSome
#eval primesUnder10.head?
```

```anchorInfo headSome
some 2
```

しかし、これを空リストで試そうとすると、以下の2つのエラーを出します：

```anchor headNoneBad
#eval [].head?
```

```anchorError headNoneBad
don't know how to synthesize implicit argument `α`
  @List.nil ?m.3
context:
⊢ Type ?u.71462
```

```anchorError headNoneBad
don't know how to synthesize implicit argument `α`
  @_root_.List.head? ?m.3 []
context:
⊢ Type ?u.71462
```

:::

:::paragraph
これは Lean が式の型を完全に決定できなかったためです。特に、{anchorName fragments}`List.head?` の暗黙の型引数も、{anchorName fragments}`List.nil` の暗黙の型引数も見つけられませんでした。Lean の出力での {lit}`?m.XYZ` は推論できなかったプログラムの一部を表しています。これらの未知の部分は_メタ変数_（metavariables）と呼ばれ、エラーメッセージに時折現れます。式を評価するために、Lean はその型を見つけられる必要があります。しかし、空リストは1つも要素を持たないことから型が見つからないため、上記の式の型を得ることができません。型を明示的に指定することで、Lean は処理を進めることができます：

```anchor headNone
#eval [].head? (α := Int)
```

```anchorInfo headNone
none
```

この型は型注釈で与えることも可能です：

```anchor headNoneTwo
#eval ([] : List Int).head?
```

```anchorInfo headNoneTwo
none
```

エラーメッセージは有用な手がかりを与えてくれます。どちらのメッセージも、足りない暗黙の引数を記述するために、_同じ_メタ変数を使用しています。これは Lean が解の実際の値を決定できなかったにもかかわらず、2つの足りない部分が解を共有するだろうと判断したことを意味します。

:::

## {lit}`Prod`
%%%
tag := "prod"
%%%

{anchorName Prod}`Prod` 構造体は「Product」の略で、2つの値を結合する一般的な方法です。例えば、{anchorTerm fragments}`Prod Nat String` は {anchorName fragments}`Nat` と {anchorName fragments}`String` を含みます。つまり、{anchorTerm natPoint}`PPoint Nat` は {anchorTerm fragments}`Prod Nat Nat` に置き換えることができます。{anchorName fragments}`Prod` はC#のタプル、Kotlinの {Kotlin}`Pair` 型と {Kotlin}`Triple` 型、C++の {cpp}`tuple` によく似ています。実用に際しては、{anchorName Point}`Point` のような単純な場合であってももっぱら独自の構造体を定義することが最善です。というのもこのような固有の用語によってコードが読みやすくなるからです。さらに、構造体型を定義することで、異なるドメイン概念に異なる型を割り当て、それらが混在することを防ぐことでより多くのエラーを検出できます。

一方、新しい型を定義するオーバーヘッドに見合わないケースもあります。加えて、いくつかのライブラリは「ペア」以上の具体的な概念がないほど十分汎用的です。そして最後に、標準ライブラリには様々な便利関数が含まれており、組み込みのペア型をより簡単に扱うことができます。

:::paragraph
構造体 {anchorName Prod}`Prod` は2つの型引数で定義されています：

```anchor Prod
structure Prod (α : Type) (β : Type) : Type where
  fst : α
  snd : β
```

:::

:::paragraph
リストは頻繁に使われるため、読みやすくなる特別な構文があります。同じ理由で、積の型とコンストラクタも特別な構文を持っています。{anchorTerm ProdSugar}`Prod α β` 型は通常 {anchorTerm ProdSugar}`α × β` と表記されます。これは集合のデカルト積の通常の表記を反映したものです。同様に、ペアを表す通常の数学的記法が {anchorName ProdSugar}`Prod` でも利用できます。つまり、以下のように書く代わりに：

```anchor fivesStruct
def fives : String × Int := { fst := "five", snd := 5 }
```

次のように書けます:

```anchor fives
def fives : String × Int := ("five", 5)
```

:::

:::paragraph

どちらの記法も右結合です。つまり、以下の定義は等価です:

```anchor sevens
def sevens : String × Int × Nat := ("VII", 7, 4 + 3)
```

```anchor sevensNested
def sevens : String × (Int × Nat) := ("VII", (7, 4 + 3))
```

言い換えれば、2つ以上の型を持つすべての積とそれに対応するコンストラクタは、実際には裏でネストされた積とネストされたペアなのです。

:::


## {anchorName Sum}`Sum`
%%%
tag := "Sum"
%%%

{anchorName Sum}`Sum` データ型は、2つの異なる型の値を選択できるようにする汎用的な方法です。例えば、{anchorTerm fragments}`Sum String Int` は {anchorName fragments}`String` か {anchorName fragments}`Int` のどちらかです。{anchorName Prod}`Prod` と同様に、{anchorName Sum}`Sum` は非常に汎用的なコードを書く時や、ドメイン固有の型が無いような非常に小さなコードで使用するか、標準ライブラリに便利な関数があるときに使用します。たいていの場合、カスタムの帰納型を使用する方が読みやすく、保守性も高くなります。

:::paragraph
{anchorTerm Sumαβ}`Sum α β` 型の値は、コンストラクタ {anchorName Sum}`inl` を {anchorName Sum}`α` 型の値に適用したものか、コンストラクタ {anchorName Sum}`inr` を {anchorName Sum}`β` 型の値に適用したかのどちらかです：

```anchor Sum
inductive Sum (α : Type) (β : Type) : Type where
  | inl : α → Sum α β
  | inr : β → Sum α β
```

これらの名前はそれぞれ「左埋め込み(left injection)」と「右埋め込み(right injection)」の略です。{anchorName Prod}`Prod` にデカルト積の記法が使われるように、{anchorName SumSugar}`Sum` には「丸で囲んだプラス」記法が使われ、{anchorTerm SumSugar}`Sum α β` は {anchorTerm SumSugar}`α ⊕ β` とも書き表されます。{anchorName FakeSum}`Sum.inl` と {anchorName FakeSum}`Sum.inr` には特別な構文はありません。

:::

:::paragraph
例として、ペットの名前に犬の名前と猫の名前のどちらもあり得る場合、それらを表す型を文字列の和として導入することができます。

```anchor PetName
def PetName : Type := String ⊕ String
```

実際のプログラムでは通常、このような目的のためには情報量の多いコンストラクタ名でカスタムの帰納的データ型を定義する方がよいでしょう。ここでは犬の名前には {anchorName animals}`Sum.inl` を、猫の名前には {anchorName animals}`Sum.inr` を使用します。これらのコンストラクタを使用して、動物の名前のリストを書くことができます：

```anchor animals
def animals : List PetName :=
  [Sum.inl "Spot", Sum.inr "Tiger", Sum.inl "Fifi",
   Sum.inl "Rex", Sum.inr "Floof"]
```

:::

:::paragraph
2つのコンストラクタを区別するために、パターンマッチを使うことができます。例えば、動物の名前のリストに含まれる犬の数（つまり、{anchorName howManyDogs}`Sum.inl` コンストラクタの数）を数える関数は次のようになります：

```anchor howManyDogs
def howManyDogs (pets : List PetName) : Nat :=
  match pets with
  | [] => 0
  | Sum.inl _ :: morePets => howManyDogs morePets + 1
  | Sum.inr _ :: morePets => howManyDogs morePets
```

関数呼び出しは中置演算子より前に評価されるため、{anchorTerm howManyDogsAdd}`howManyDogs morePets + 1` は {anchorTerm howManyDogsAdd}`(howManyDogs morePets) + 1` と同じです。予想通り、{anchor dogCount}`#eval howManyDogs animals` は {anchorInfo dogCount}`3` を返します。
:::

## {anchorName Unit}`Unit`
%%%
tag := "Unit"
%%%

:::paragraph
{anchorName Unit}`Unit` は {anchorName Unit}`unit` と呼ばれる引数のないコンストラクタを1つだけもつ型です。つまり、引数のないコンストラクタを適用した単一の値のみを記述します。{anchorName Unit}`Unit` は以下のように定義されます：

```anchor Unit
inductive Unit : Type where
  | unit : Unit
```

:::

:::paragraph
単体では {anchorName Unit}`Unit` は特に役に立ちません。しかし、多相なプログラムでは、足りないデータのプレースホルダとして使用することができます。例えば、以下の帰納的データ型は算術式を表します：

```anchor ArithExpr
inductive ArithExpr (ann : Type) : Type where
  | int : ann → Int → ArithExpr ann
  | plus : ann → ArithExpr ann → ArithExpr ann → ArithExpr ann
  | minus : ann → ArithExpr ann → ArithExpr ann → ArithExpr ann
  | times : ann → ArithExpr ann → ArithExpr ann → ArithExpr ann
```

型引数の {anchorName ArithExpr}`ann` は注釈を表し、各コンストラクタは注釈されています。パースされた結果の式はソース中の位置を注釈しているかもしれないため、{anchorTerm ArithExprEx}`ArithExpr SourcePos` の戻り値の型はパーサがそれぞれの部分式に {anchorName ArithExprEx}`SourcePos` を置くことを保証します。しかし、パーサから来ない式はソース中の位置を持たないため、その型は {anchorTerm ArithExprEx}`ArithExpr Unit` となります。

:::

さらに、すべての Lean での関数は引数を持つため、ほかの言語での引数が無い関数は、{anchorName ArithExprEx}`Unit` 引数を取る関数として表すことができます。戻り値の観点では、{anchorName ArithExprEx}`Unit` 型はC言語から派生した言語での {CSharp}`void` 型に似ています。C言語ファミリーでは、{CSharp}`void` を返す関数は呼び出し元に制御を返すが、興味深い値を返すことはありません。{anchorName ArithExprEx}`Unit` は意図的に興味のない値であることで、型システムの中に特別な目的の {CSharp}`void` 機能を必要とすることなく、これを表現することができます。Unit のコンストラクタは空の括弧で書くことができます：{anchorTerm unitParens}`() : Unit`

## {lit}`Empty`
%%%
tag := "Empty"
%%%

{anchorName fragments}`Empty` データ型はコンストラクタを一切持ちません。よってこれは到達不可能なコードを意味します。なぜなら、どんな関数呼び出しの列も {anchorName fragments}`Empty` 型の値で終了することは無いからです。

{anchorName fragments}`Empty` は {anchorName fragments}`Unit` ほど頻繁には使われません。しかし、特殊なコンテキストでは役に立ちます。多くの多相データ型では、すべてのコンストラクタですべての型引数を使用するわけではありません。たとえば、{anchorName animals}`Sum.inl` と {anchorName animals}`Sum.inr` はそれぞれ {anchorName fragments}`Sum` の型引数を1つしか使用しません。{anchorName fragments}`Empty` を {anchorName fragments}`Sum` の型引数の1つとして使用することで、プログラムの特定の時点でコンストラクタの1つを除外することができます。これにより、追加の制限があるコンテキストでジェネリックなコードを使用することができます。

## 名前について: 和(Sum)、積(Product)、単位(Unit)
%%%
tag := "sum-products-units"
%%%

一般的に、複数のコンストラクタを持つ型は_直和型_（sum type）と呼ばれ、単一のコンストラクタが複数の引数を取る型は {deftech}_直積型_（product types）と呼ばれます。これらの用語は、通常の算術で使われる和と積に関連しています。この関係は、関係する型が有限個の値を含む場合に最もわかりやすいでしょう。{anchorName SumProd}`α` と {anchorName SumProd}`β` がそれぞれ $`n` 個と $`k` 個の異なる値を含む型だとすると、{anchorTerm SumProd}`α ⊕ β` は $`n + k` 個の異なる値を含み、{anchorTerm SumProd}`α × β` は $`n \times k` 個の異なる値を含みます。たとえば {anchorName fragments}`Bool` は {anchorName BoolNames}`true` と {anchorName BoolNames}`false` の2つの値を持ち、{anchorName Unit}`Unit` には {anchorName BooloUnit}`Unit.unit` という1つの値があります。積 {anchorTerm fragments}`Bool × Unit` は2つの値 {anchorTerm BoolxUnit}`(true, Unit.unit)` と {anchorTerm BoolxUnit}`(false, Unit.unit)` を持ち、和 {anchorTerm fragments}`Bool ⊕ Unit` は3つの値 {anchorTerm BooloUnit}`Sum.inl true` と {anchorTerm BooloUnit}`Sum.inl false` 、{anchorTerm BooloUnit}`Sum.inr Unit.unit` を持ちます。これと同様に、 $`2 \times 1 = 2` と $`2 + 1 = 3` となります。

# 見るかもしれないメッセージ
%%%
tag := "polymorphism-messages"
%%%

:::paragraph
すべての定義可能な構造体や帰納型が {anchorTerm Prod}`Type` 型を持つわけではありません。特に、コンストラクタが引数として任意の型を取る場合、帰納型は異なる型を持たなければなりません。これらのエラーは通常、「宇宙レベル」について述べています。例えば、この帰納型について：

```anchor TypeInType
inductive MyType : Type where
  | ctor : (α : Type) → α → MyType
```

Leanは以下のエラーを出します：

```anchorError TypeInType
Invalid universe level in constructor `MyType.ctor`: Parameter `α` has type
  Type
at universe level
  2
which is not less than or equal to the inductive type's resulting universe level
  1
```

後の章では、なぜそうなるか、どのように定義を修正すればうまくいくのかを説明します。今の時点では、型をコンストラクタの引数ではなく、帰納型全体の引数にしてみてください。
:::

:::paragraph
同様に、コンストラクタの引数が定義されているデータ型を引数とする関数である場合、その定義は却下されます。例えば以下の定義について：

```anchor Positivity
inductive MyType : Type where
  | ctor : (MyType → Int) → MyType
```

このようなメッセージが出力されます：

```anchorError Positivity
(kernel) arg #1 of 'MyType.ctor' has a non positive occurrence of the datatypes being declared
```

技術的な理由から、このようなデータ型を許可すると、Leanの内部論理が損なわれる可能性があり、定理証明として使用するのに適さなくなります。
:::

:::paragraph
2つのパラメータを受け取る再帰関数では、ペアをマッチさせるのではなく、各パラメータを個別にマッチさせるべきです。そうしないと、より小さい値で再帰呼び出しが行われているかを調べる Lean の仕組みが、入力値と再帰呼び出しの引数のつながりを把握できません。たとえば、2つのリストが同じ長さかどうかを判定する次の関数は拒否されます：

```anchor sameLengthPair
def sameLength (xs : List α) (ys : List β) : Bool :=
  match (xs, ys) with
  | ([], []) => true
  | (x :: xs', y :: ys') => sameLength xs' ys'
  | _ => false
```

エラーメッセージは次のとおりです：

```anchorError sameLengthPair
fail to show termination for
  sameLength
with errors
failed to infer structural recursion:
Not considering parameter α of sameLength:
  it is unchanged in the recursive calls
Not considering parameter β of sameLength:
  it is unchanged in the recursive calls
Cannot use parameter xs:
  failed to eliminate recursive application
    sameLength xs' ys'
Cannot use parameter ys:
  failed to eliminate recursive application
    sameLength xs' ys'


Could not find a decreasing measure.
The basic measures relate at each recursive call as follows:
(<, ≤, =: relation proved, ? all proofs failed, _: no proof attempted)
              xs ys
1) 1760:28-46  ?  ?
Please use `termination_by` to specify a decreasing measure.
```

この問題は、入れ子になったパターンマッチングで解決できます：

```anchor sameLengthOk1
def sameLength (xs : List α) (ys : List β) : Bool :=
  match xs with
  | [] =>
    match ys with
    | [] => true
    | _ => false
  | x :: xs' =>
    match ys with
    | y :: ys' => sameLength xs' ys'
    | _ => false
```

次の節で説明する {ref "simultaneous-matching"}[同時パターンマッチング]は、この問題を解決するもう1つの方法です。多くの場合、より洗練されています。
:::

:::paragraph
帰納的な型の引数を忘れると、混乱を招くメッセージになることもあります。例えば、{anchorTerm MissingTypeArg}`ctor` の型の {anchorName MissingTypeArg}`MyType` に引数 {anchorName MissingTypeArg}`α` が渡されていない場合です：

```anchor MissingTypeArg
inductive MyType (α : Type) : Type where
  | ctor : α → MyType
```

Leanはこれに対して以下のエラーを返します:

```anchorError MissingTypeArg
type expected, got
  (MyType : Type → Type)
```

このエラーメッセージは {anchorName MissingTypeArg}`MyType` の型は {anchorTerm MissingTypeArgT}`Type → Type` であり、型そのものを記述していないと言っています。{anchorName MissingTypeArg}`MyType` が実際の正真正銘の型になるためには、引数を必要とします。

:::

:::paragraph
定義の型シグネチャなど、ほかのコンテキストで型引数が省略された場合にも、同じメッセージが表示されることがあります：

```anchor MyTypeDef
inductive MyType (α : Type) : Type where
  | ctor : α → MyType α
```

```anchor MissingTypeArg2
def ofFive : MyType := ctor 5
```

```anchorError MissingTypeArg2
type expected, got
  (MyType : Type → Type)
```

:::

:::paragraph
多相型を使う式を評価すると、Lean が値を表示できない状況になることがあります。{anchorTerm evalAxe}`#eval` コマンドは与えられた式を評価し、その式の型を使って結果の表示方法を決定します。関数などの一部の型では、この処理は失敗します。しかし、他のほとんどの型では、Lean が問題なく表示用コードを自動生成できます。たとえば、Lean に {anchorName WoodSplittingTool}`WoodSplittingTool` 用の専用の表示コードを用意する必要はありません：
```anchor WoodSplittingTool
inductive WoodSplittingTool where
  | axe
  | maul
  | froe
```
```anchor evalAxe
#eval WoodSplittingTool.axe
```
```anchorInfo evalAxe
WoodSplittingTool.axe
```
しかし、ここで Lean が使う自動化には限界があります。{anchorName allTools}`allTools` は3つのツールすべてのリストです：
```anchor allTools
def allTools : List WoodSplittingTool := [
  WoodSplittingTool.axe,
  WoodSplittingTool.maul,
  WoodSplittingTool.froe
]
```
それを評価するとエラーになります：
```anchor evalAllTools
#eval allTools
```
```anchorError evalAllTools
Could not synthesize a `ToExpr`, `Repr`, or `ToString` instance for type
  List WoodSplittingTool
```
これは、Lean がリストを表示するために組み込みテーブルのコードを使おうとするためです。しかし、このコードを使うには {anchorName WoodSplittingTool}`WoodSplittingTool` 用の表示コードがすでに存在している必要があります。このエラーを回避するには、データ型の定義時にこの表示コードを生成するよう Lean に指示します。{anchorTerm evalAllTools}`#eval` の一部として最後に生成するのではなく、定義に {anchorTerm Firewood}`deriving Repr` を追加して指示します：
```anchor Firewood
inductive Firewood where
  | birch
  | pine
  | beech
deriving Repr
```
{anchorName Firewood}`Firewood` のリストを評価すると成功します：
```anchor allFirewood
def allFirewood : List Firewood := [
  Firewood.birch,
  Firewood.pine,
  Firewood.beech
]
```
```anchor evalAllFirewood
#eval allFirewood
```
```anchorInfo evalAllFirewood
[Firewood.birch, Firewood.pine, Firewood.beech]
```
:::

# 演習問題
%%%
tag := "polymorphism-exercises"
%%%

 * リストの最後の要素を探す関数を書いてください。これは {anchorName fragments}`Option` を返すべきです。
 * リストの中で与えられた述語を満たす最初の要素を探す関数を書いてください。定義は {anchorTerm List.findFirst?Ex}`def List.findFirst? {α : Type} (xs : List α) (predicate : α → Bool) : Option α := …` から始めてください。
 * ペアの2つのフィールドを互いに交換する関数 {anchorName Prod.switchEx}`Prod.switch` を書いてください。定義は {anchor Prod.switchEx}`def Prod.switch {α β : Type} (pair : α × β) : β × α := …` から始めてください。
 * カスタムのデータ型を使って {anchorName PetName}`PetName` の例を書き換えて、{anchorName Sum}`Sum` のバージョンを比較してください。
 * 2つのリストのペアを紐づける関数 {anchorName zipEx}`zip` を書いてください。出力されるリストは入力のリストのうち短い方と同じ長さにしてください。定義は {anchor zipEx}`def zip {α β : Type} (xs : List α) (ys : List β) : List (α × β) := …` から始めてください。
 * リストの先頭から $`n` 個の要素を返す多相関数 {anchorName takeOne}`take` を書いてください。ここで $`n` は {anchorName fragments}`Nat` です。もしリストの要素が $`n` 個未満の場合、出力のリストは入力のリスト全体にしてください。また {anchorTerm takeThree}`#eval take 3 ["bolete", "oyster"]` は {anchorInfo takeThree}`["bolete", "oyster"]` を出力し、{anchor takeOne}`#eval take 1 ["bolete", "oyster"]` は {anchorInfo takeOne}`["bolete"]` を出力させてください。
 * 型と算術の間の類似を使って、直積を直和に分配する関数を書いてください。言い換えると、この型は {anchorTerm distr}`α × (β ⊕ γ) → (α × β) ⊕ (α × γ)` になります。
 * 型と算術の間の類似を使って、2倍が和になる関数を書いてください。言い換えると、この方は {anchorTerm distr}`Bool × α → α ⊕ α` になります。
