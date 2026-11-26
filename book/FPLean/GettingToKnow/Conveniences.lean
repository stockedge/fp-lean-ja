module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Intro"


#doc (Manual) "その他の便利な機能" =>
%%%
tag := "getting-to-know-conveniences"
file := "Additional-Conveniences"
%%%

Leanにはプログラムをより簡潔にする便利な機能がたくさんあります。

# 自動的な暗黙パラメータ
%%%
tag := "automatic-implicit-parameters"
%%%

:::paragraph
Lean で多相関数を書く場合、基本的にすべての暗黙パラメータを列挙する必要はありません。その代わりに、単にそれらを参照するだけでよいのです。Lean が引数に現れなかった変数の型を決定できる場合、それらは自動的に暗黙のパラメータとして挿入されます。例えば、先ほどの {anchorName lengthImp}`length` の定義について：

```anchor lengthImp
def length {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | y :: ys => Nat.succ (length ys)
```

{anchorTerm lengthImp}`{α : Type}` を書かずに定義できます：

```anchor lengthImpAuto
def length (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | y :: ys => Nat.succ (length ys)
```

これにより、多くの暗黙パラメータをとるような高度に多相的な定義を大幅に簡略化することができます。

:::

# パターンマッチによる定義
%%%
tag := "pattern-matching-definitions"
%%%

{kw}`def` で関数を定義するとき、引数に名前をつけてもすぐにパターンマッチに適用してしまうケースはよくあります。例えば、{anchorName lengthImpAuto}`length` では引数 {anchorName lengthImpAuto}`xs` は {kw}`match` でのみ使用されます。このような状況では、引数に名前を付けずに {kw}`match` 式のケースを直接書くことができます。

:::paragraph
最初のステップは、引数の型をコロンの右側に移動させることです。例えば {anchorName lengthMatchDef}`length` の型は {anchorTerm lengthMatchDef}`List α → Nat` となります。次に、{lit}`:=` をパターンマッチの各ケースで置き換えます：

```anchor lengthMatchDef
def length : List α → Nat
  | [] => 0
  | y :: ys => Nat.succ (length ys)
```

この構文は複数の引数を取る関数を定義するのにも使えます。この場合、パターンはカンマで区切られます。例えば、{anchorName drop}`drop` は整数値 $`n` とリストを受け取り、先頭から $`n` 個の要素を取り除いたリストを返します。

```anchor drop
def drop : Nat → List α → List α
  | Nat.zero, xs => xs
  | _, [] => []
  | Nat.succ n, x :: xs => drop n xs
```

:::

:::paragraph

名前の付いた引数とパターンを同じ定義で使用することもできます。例えば、デフォルト値とオプション値を受け取り、オプション値が {anchorName fromOption}`none` の場合はデフォルト値を返す関数を書くことができます：

```anchor fromOption
def fromOption (default : α) : Option α → α
  | none => default
  | some x => x
```

この関数は標準ライブラリに {anchorTerm fragments}`Option.getD` という名前で定義されており、ドット記法で呼び出すことができます：

```anchor getD
#eval (some "salmonberry").getD ""
```


```anchorInfo getD
"salmonberry"
```


```anchor getDNone
#eval none.getD ""
```


```anchorInfo getDNone
""
```

:::

# ローカル定義
%%%
tag := "local-definitions"
%%%

計算の途中のステップに名前を付けると便利なことが多いものです。多くの場合、こうした中間値はそれだけで有用な概念を表しており、明示的に名前をつけることでプログラムを読みやすくすることができます。また中間値が複数回使われる場合もあります。ほかの多くの言語と同じように、Leanにて同じコードを2回書くと2回計算されることになる一方で、結果を変数に保存すると計算結果が保存されて再利用されることになります。

:::paragraph

例えば、{anchorName unzipBad}`unzip` はペアからなるリストをリストのペアに変換する関数です。ペアのリストが空の場合、{anchorName unzipBad}`unzip` の結果は空のリストのペアになります。ペアのリストの先頭にペアがある場合、そのペアの2つのフィールドが残りのリストを unzip した結果に追加されます。この {anchorName unzipBad}`unzip` の定義を完全に起こすと以下のようになります：

```anchor unzipBad
def unzip : List (α × β) → List α × List β
  | [] => ([], [])
  | (x, y) :: xys =>
    (x :: (unzip xys).fst, y :: (unzip xys).snd)
```

残念ながら、このコードには問題があります: これは必要以上に遅いのです。ペアのリストの各要素が2回の再帰呼び出しを行うため、この関数には指数関数的な時間がかかります。しかし、どちらの再帰呼び出しも結果は同じであるため、再帰呼び出しを2回行う必要はありません。
:::

:::paragraph
Lean では再帰呼び出しの結果を {kw}`let` を使って名前を付け、保存することができます。{kw}`let` によるローカル定義は {kw}`def` によるトップレベル定義と似ています：この構文ではローカル定義する名前、必要であれば引数、型シグネチャ、そして {lit}`:=` に続く本体を取ります。ローカル定義の後、この定義が使用可能な式（ {kw}`let` 式の_本体_（body）と呼ばれます）は次の行からかつ {kw}`let` キーワードが定義された列と同じかそれよりも後ろから始まる必要があります。{anchorName unzip}`unzip` での {kw}`let` によるローカル定義は次のようになります：

```anchor unzip
def unzip : List (α × β) → List α × List β
  | [] => ([], [])
  | (x, y) :: xys =>
    let unzipped : List α × List β := unzip xys
    (x :: unzipped.fst, y :: unzipped.snd)
```

{kw}`let` を1行で使用するには、ローカル定義と本体をセミコロンで区切ります。
:::

:::paragraph
{kw}`let` を使用したローカル定義では、1つのパターンでデータ型のすべてのケースにマッチする場合であればパターンマッチを使うこともできます。{anchorName unzip}`unzip` の場合、再帰呼び出しの結果はペアになります。ペアは単一のコンストラクタしか持たないので、{anchorName unzip}`unzipped` という名前をペアのパターンに置き換えることができます：

```anchor unzipPat
def unzip : List (α × β) → List α × List β
  | [] => ([], [])
  | (x, y) :: xys =>
    let (xs, ys) : List α × List β := unzip xys
    (x :: xs, y :: ys)
```

{kw}`let` を使ったパターンをうまく使えば、手作業でアクセサの呼び出しを書くよりもコードを読みやすくすることができます。
:::

:::paragraph
{kw}`let` と {kw}`def` の最大の違いは再帰的な {kw}`let` 定義は {kw}`let rec` と書いて明示的に示さなければならない点です。例えば、リストを反転させる方法の1つに、以下の定義のような再帰的な補助関数を用いるものがあります：

```anchor reverse
def reverse (xs : List α) : List α :=
  let rec helper : List α → List α → List α
    | [], soFar => soFar
    | y :: ys, soFar => helper ys (y :: soFar)
  helper xs []
```

補助関数は入力リストを下向きに進み、そのたびに1つの要素を {anchorName reverse}`soFar` に移動していきます。入力リストの最後に到達すると、{anchorName reverse}`soFar` には入力されたリストの逆順が格納されます。
:::

# 型推論
%%%
tag := "type-inference"
%%%

:::paragraph
多くの場合、Lean は式の型を自動的に決定することができます。このような場合、（ {kw}`def` による）トップレベルの定義と（ {kw}`let` による）ローカル定義のどちらでも明示的な型の省略ができます。例えば、再帰的に呼び出される {anchorName unzipNT}`unzip` には注釈は不要です：

```anchor unzipNT
def unzip : List (α × β) → List α × List β
  | [] => ([], [])
  | (x, y) :: xys =>
    let unzipped := unzip xys
    (x :: unzipped.fst, y :: unzipped.snd)
```

:::

経験則として、（文字列や数値のような）リテラル値の型を省略することは通常うまくいきます。ただし、Lean はリテラルの数値に対して意図した型よりも特殊な型を選ぶことがあります。Lean は関数適用の型を決定することができます、というのもすでに引数の型と戻り値の型を知っているからです。関数の定義で戻り値の型を省略することはよくありますが、関数のパラメータには通常注釈が必要です。先ほどの {anchorName unzipNT}`unzipped` のような関数ではない定義においては、その本体が型注釈を必要とせず、かつ定義の本体が関数適用である場合は型注釈を必要としません。

:::paragraph
明示的な {kw}`match` 式を使用する場合、{anchorName unzipNRT}`unzip` の戻り値の型を省略することができます：

```anchor unzipNRT
def unzip (pairs : List (α × β)) :=
  match pairs with
  | [] => ([], [])
  | (x, y) :: xys =>
    let unzipped := unzip xys
    (x :: unzipped.fst, y :: unzipped.snd)
```

:::

:::paragraph

一般論として、型注釈は少なすぎるよりは多すぎる方が良いです。まず、明示的な型は読み手にコードの前提を伝えます。たとえ Lean によって型が決定できるものでも、Lean に型情報をいちいち問い合わせることなくコードを読むことができます。第二に、明示的な型はエラーの特定に役立ちます。プログラムが型について明示的であればあるほど、エラーメッセージはより有益なものになります。これは Lean に限らず非常に表現力豊かな型システムを持つ言語では特に重要です。第三に、型が明示されていることによって、そもそもプログラムを書くのが簡単になります。型は仕様であり、コンパイラのフィードバックは仕様を満たすプログラムを書くのに役立つツールになります。最後に、Lean の型推論はベストエフォートなシステムです。Lean の型システムは非常に表現力が豊かであるため、すべての式に対して「最良」な型や最も一般的な型を見つけることができません。つまり、型が得られたとしても、それが与えられたアプリケーションにとって「正しい」型であるという保証はないということです。例えば、{anchorTerm fourteenNat}`14` は {anchorName length1}`Nat` にも {anchorName fourteenInt}`Int` にもなり得ます：

```anchor fourteenNat
#check 14
```


```anchorInfo fourteenNat
14 : Nat
```


```anchor fourteenInt
#check (14 : Int)
```

```anchorInfo fourteenInt
14 : Int
```

:::

:::paragraph
型注釈が欠落すると、エラーメッセージがわかりづらくなります。{anchorName unzipNoTypesAtAll}`unzip` の定義からすべての型を省略すると：

```anchor unzipNoTypesAtAll
def unzip pairs :=
  match pairs with
  | [] => ([], [])
  | (x, y) :: xys =>
    let unzipped := unzip xys
    (x :: unzipped.fst, y :: unzipped.snd)
```

{kw}`match` 式について以下のようなメッセージが出力されます：

```anchorError unzipNoTypesAtAll
Invalid match expression: This pattern contains metavariables:
  []
```

これは {kw}`match` が受け取った検査対象の値の型を知る必要がありますが、その型が利用できなかったためです。「metavariable（メタ変数）」とはプログラムの未知の部分のことで、エラーメッセージでは {lit}`?m.XYZ` と書かれます。これについては {ref "polymorphism"}[「多相性」節] で解説しています。このプログラムでは、引数の型注釈が必要です。
:::

:::paragraph
非常に単純なプログラムであっても、型注釈を必要とするものがあります。例えば、恒等関数は渡された引数をそのまま返すだけの関数です。引数と型注釈を使うと次のようになります：

```anchor idA
def id (x : α) : α := x
```

Leanはこの戻り値の型を自力で決定できます：

```anchor idB
def id (x : α) := x
```

ここで引数の型を削除すると、以下のエラーを引き起こします：

```anchor identNoTypes
def id x := x
```


```anchorError identNoTypes
Failed to infer type of binder `x`
```
:::

一般的に、「failed to infer（推論に失敗）」のようなメッセージやメタ変数に言及したメッセージは型注釈が足りていないというサインであることが多いです。特にLeanを学習している段階においては、ほとんどの型を明示的に提供することが有用です。

# 一斉パターンマッチ
%%%
tag := "simultaneous-matching"
%%%

:::paragraph

パターンマッチング式は、パターンマッチング定義と同様に、一度に複数の値にマッチすることができます。検査する式とマッチするパターンは、定義に使われる構文と同じようにカンマで区切って記述します。以下は一斉パターンマッチを使用するバージョンの {anchorName dropMatch}`drop` です：

```anchor dropMatch
def drop (n : Nat) (xs : List α) : List α :=
  match n, xs with
  | Nat.zero, ys => ys
  | _, [] => []
  | Nat.succ n , y :: ys => drop n ys
```

:::

:::paragraph

同時パターンマッチングはペアのパターンマッチに似ていますが、重要な違いがあります。Lean は、マッチ対象の式とパターンの結びつきを追跡します。この情報は、停止性のチェックや静的な型情報の伝播などの目的で使われます。その結果、ペアにマッチするバージョンの {anchorName sameLengthPair}`sameLength` は停止性チェッカに拒否されます。間にペアが挟まり、{anchorName sameLengthPair}`xs` と {anchorTerm sameLengthPair}`x :: xs'` の結びつきが不明瞭になるためです：

```anchor sameLengthPair
def sameLength (xs : List α) (ys : List β) : Bool :=
  match (xs, ys) with
  | ([], []) => true
  | (x :: xs', y :: ys') => sameLength xs' ys'
  | _ => false
```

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
1) 1748:28-46  ?  ?
Please use `termination_by` to specify a decreasing measure.
```

両方のリストを同時にマッチする場合は受け入れられます：

```anchor sameLengthOk2
def sameLength (xs : List α) (ys : List β) : Bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => sameLength xs' ys'
  | _, _ => false
```

:::

# 整数のパターンマッチ
%%%
tag := "natural-number-patterns"
%%%

:::paragraph

{ref "datatypes-and-patterns"}[「データ型・パターン・再帰」]の節において、{anchorName even}`even` は次のように定義されていました：

```anchor even
def even (n : Nat) : Bool :=
  match n with
  | Nat.zero => true
  | Nat.succ k => not (even k)
```

リストのパターンマッチを {anchorName length1}`List.cons` や {anchorName length1}`List.nil` を使うよりも読みやすくするための特別な構文があるように、自然数もリテラル数値と {anchorTerm evenFancy}`+` を使ってマッチさせることができます。例えば、{anchorName evenFancy}`even` は以下のように定義することもできます：

```anchor evenFancy
def even : Nat → Bool
  | 0 => true
  | n + 1 => not (even n)
```

この記法では、{anchorTerm evenFancy}`+` パターンの引数は異なる役割を果たします。裏側では、左の引数（上の {anchorName evenFancy}`n` ）は何かしらの数値の {anchorName even}`Nat.succ` パターンの引数になり、右の引数（上の {anchorTerm evenFancy}`1` ）はパターンにラップする {anchorName even}`Nat.succ` の数を決定します。さて、次に {anchorName explicitHalve}`halve` 関数の明示的なパターンでは {anchorName explicitHalve}`Nat` を2で割って余りを落とします：

```anchor explicitHalve
def halve : Nat → Nat
  | Nat.zero => 0
  | Nat.succ Nat.zero => 0
  | Nat.succ (Nat.succ n) => halve n + 1
```

このパターンマッチは数値リテラルと {anchorTerm halve}`+` で置き換えることができます：

```anchor halve
def halve : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halve n + 1
```

この裏側では、上記二つの定義はどちらも完全に等価です。ここで覚えておいてほしいこととして、{anchorTerm halve}`halve n + 1` は {anchorTerm halveParens}`(halve n) + 1` と等価であり、{anchorTerm halveParens}`halve (n + 1)` とは等価ではありません。

:::

:::paragraph

この構文を使う場合、{anchorTerm halveFlippedPat}`+` の第二引数は常に {anchorName halveFlippedPat}`Nat` のリテラルでなければなりません。また加算は可換であるにもかかわらず、パターン内の引数を反転させると次のようなエラーになることがあります：

```anchor halveFlippedPat
def halve : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 + n => halve n + 1
```

```anchorError halveFlippedPat
Invalid pattern(s): `n` is an explicit pattern variable, but it only occurs in positions that are inaccessible to pattern matching:
  .(Nat.add 2 n)
```

この制限により、Leanはパターン内で {anchorTerm halveFlippedPat}`+` 表記を使用する場合はすべて、その基礎となる {anchorName even}`Nat.succ` 表記に変換することができます。

:::

# 無名関数
%%%
tag := "anonymous-functions"
%%%

:::paragraph

Lean の関数はトップレベルで定義する必要はありません。式としての関数は {kw}`fun` 構文で生成されます。関数式はキーワード {kw}`fun` で始まり、1つ以上のパラメータが続き、その後に {lit}`=>` を挟んで返される式が続きます。例えば、ある数値に1を足す関数は次のように書くことができます：

```anchor incr
#check fun x => x + 1
```

```anchorInfo incr
fun x => x + 1 : Nat → Nat
```

型注釈は {kw}`def` と同じように括弧とコロンを使って記述します：

```anchor incrInt
#check fun (x : Int) => x + 1
```


```anchorInfo incrInt
fun x => x + 1 : Int → Int
```

同じように、暗黙パラメータは波括弧を使って記述します：

```anchor identLambda
#check fun {α : Type} (x : α) => x
```

```anchorInfo identLambda
fun {α} x => x : {α : Type} → α → α
```

この無名関数式のスタイルはしばしば_ラムダ式_（lambda expression）と呼ばれます、というのもLeanではキーワード {kw}`fun` に対応するプログラミング言語の数学的な記述で使われる典型的な表記法はギリシャ文字のλ（ラムダ）だからです。Leanでも {kw}`fun` の代わりに {kw}`λ` を使うことができますが、{kw}`fun` と書く方が一般的です。

:::

:::paragraph

無名関数は {kw}`def` で使われる複数パターンのスタイルもサポートしています。例えば、ある自然数に対して、もし存在するならそのひとつ前を返す関数は以下のように書けます：

```anchor predHuh
#check fun
  | 0 => none
  | n + 1 => some n
```


```anchorInfo predHuh
fun x =>
  match x with
  | 0 => none
  | n.succ => some n : Nat → Option Nat
```

この関数に対してLeanから実際に付けられる情報には、名前付き引数と {kw}`match` 式があることに注意してください。Leanの便利な構文の短縮形の多くは、裏ではより単純な構文に拡張されており、抽象化が漏れることもあります。

:::

:::paragraph

{kw}`def` を使った定義で引数を取るものは、関数式に置き換えることができます。例えば、引数を2倍にする関数は以下のように書けます：

```anchor doubleLambda
def double : Nat → Nat := fun
  | 0 => 0
  | k + 1 => double k + 2
```


無名関数が、{anchorEvalStep incrSteps 0}`fun x => x + 1` のように非常に単純な場合、関数を作成する構文はかなり冗長になります。この例では、6つの非空白文字が関数の導入に使用され、本体は3つの非空白文字で構成されています。このような単純なケースのために、Lean は省略記法を用意しています。括弧で囲まれた式の中で、中黒点 {anchorTerm incrSteps}`·` がパラメータを表し、括弧の中の式が関数の本体になります。この関数は {anchorEvalStep incrSteps 1}`(· + 1)` と書くこともできます。
:::

:::paragraph

中黒点は常に最も近い括弧から関数を生成します。例えば、{anchorEvalStep funPair 0}`(· + 5, 3)` は数字のペアを返す関数で、{anchorEvalStep pairFun 0}`((· + 5), 3)` は関数と数字のペアです。複数の点が使用された場合、それらは左から右の順に複数のパラメータになります：

```anchorEvalSteps twoDots
(· , ·) 1 2
===>
(1, ·) 2
===>
(1, 2)
```

無名関数は {kw}`def` や {kw}`let` で定義された関数とまったく同じように適用することができます。コマンド {anchor applyLambda}`#eval (fun x => x + x) 5` の結果は以下のようになります：

```anchorInfo applyLambda
10
```

一方で {anchor applyCdot}`#eval (· * 2) 5` の結果は以下のようになります：

```anchorInfo applyCdot
10
```

:::

# 名前空間
%%%
tag := "namespaces"
%%%

Leanの各名前は名前の集まりである_名前空間_（namespace）の中に存在します。名前は {lit}`.` を使って名前空間に配置されるので、{anchorName fragments}`List.map` は {lit}`List` 名前空間の {anchorName fragments}`map` という名前になります。名前空間が異なる名前同士は、たとえ同じ名前であっても衝突することはありません。つまり、{anchorName fragments}`List.map` と {anchorName fragments}`Array.map` は異なる名前です。名前空間は入れ子にすることができるので、{lit}`Project.Frontend.User.loginTime` は入れ子の名前空間 {lit}`Project.Frontend.User` 内の {lit}`loginTime` という名前になります。

:::paragraph
名前は名前空間内で直接定義することができます。例えば、{anchorName fragments}`double` という名前は {anchorName even}`Nat` 名前空間で定義することができます：

```anchor NatDouble
def Nat.double (x : Nat) : Nat := x + x
```

{anchorName even}`Nat` は型の名前でもあるので、ドット記法を使えば {anchorName even}`Nat` 型の式で {anchorName fragments}`Nat.double` を呼び出すことができる：

```anchor NatDoubleFour
#eval (4 : Nat).double
```

```anchorInfo NatDoubleFour
8
```

:::

:::paragraph

名前空間内で直接名前を定義するだけでなく、{kw}`namespace` コマンドと {kw}`end` コマンドを使用して一連の宣言を名前空間内に配置することができます。例えば、以下では名前空間 {lit}`NewNamespace` に {anchorName NewNamespace}`triple` と {anchorName NewNamespace}`quadruple` を定義しています：

```anchor NewNamespace
namespace NewNamespace
def triple (x : Nat) : Nat := 3 * x
def quadruple (x : Nat) : Nat := 2 * x + 2 * x
end NewNamespace
```

これらを参照するには、それらの名前に接頭辞 {lit}`NewNamespace.` を付けます：

```anchor tripleNamespace
#check NewNamespace.triple
```

```anchorInfo tripleNamespace
NewNamespace.triple (x : Nat) : Nat
```


```anchor quadrupleNamespace
#check NewNamespace.quadruple
```

```anchorInfo quadrupleNamespace
NewNamespace.quadruple (x : Nat) : Nat
```

:::

:::paragraph
名前空間は_開く_（open）ことができます。これによって名前空間内の名前を明示的に指定することなく使うことができるようになります。式の前に {kw}`open` {lit}`MyNamespace `{kw}`in` と書くと、その式で {lit}`MyNamespace` の内容が使用できるようになります。以下の例で、{anchorName quadrupleOpenDef}`timesTwelve` は {anchorTerm NewNamespace}`NewNamespace` を開いた後に {anchorName quadrupleOpenDef}`quadruple` と {anchorName quadrupleOpenDef}`triple` の両方を使用しています：

```anchor quadrupleOpenDef
def timesTwelve (x : Nat) :=
  open NewNamespace in
  quadruple (triple x)
```

:::

:::paragraph
名前空間はコマンドの前に開くこともできます。これにより単一の式内ではなく、コマンドのすべての部分で名前空間の内容を参照できるようになります。これを行うには、コマンドの前に {kw}`open`{lit}` ... `{kw}`in` を置きます：

```anchor quadrupleNamespaceOpen
open NewNamespace in
#check quadruple
```

```anchorInfo quadrupleNamespaceOpen
NewNamespace.quadruple (x : Nat) : Nat
```

関数のシグネチャは、名前の完全な名前空間を示します。名前空間はさらに、ファイルの残りの部分_すべて_のコマンドのために開くこともできます。これを行うには {kw}`open` のトップレベルの使用法から {kw}`in` を省略するだけです。

:::

# {lit}`if let`
%%%
tag := "if-let"
%%%

:::paragraph
直和型を持つ値を計算する場合、複数のコンストラクタの中のどれか一つだけが注目されることがよくあります。例えば、Markdownのインライン要素のサブセットを表す以下の型を考えます：

```anchor Inline
inductive Inline : Type where
  | lineBreak
  | string : String → Inline
  | emph : Inline → Inline
  | strong : Inline → Inline
```

ここで文字列要素を認識してその内容を抽出する関数を書くことができます：

```anchor inlineStringHuhMatch
def Inline.string? (inline : Inline) : Option String :=
  match inline with
  | Inline.string s => some s
  | _ => none
```

:::

:::paragraph
この関数の本体部分は、{kw}`if` を {kw}`let` と一緒に使うことでも記述できます：

```anchor inlineStringHuh
def Inline.string? (inline : Inline) : Option String :=
  if let Inline.string s := inline then
    some s
  else none
```

これはパターンマッチの {kw}`let` 構文によく似ています。違いは、{kw}`else` の場合にフォールバックするようになるため、直和型で使用できる点です。文脈によっては、{kw}`match` の代わりに {kw}`if let` を使うとコードが読みやすくなることがあります。

:::

# 構造体の位置引数
%%%
tag := "positional-structure-arguments"
%%%

{ref "structures"}[「構造体」の節] では構造体の構築の仕方について2つの方法を紹介しました：
 1. {anchorTerm pointCtor}`Point.mk 1 2` のようにコンストラクタを直接呼ぶ。
 2. {anchorTerm pointBraces}`{ x := 1, y := 2 }` のように括弧記法を使う。

文脈によっては、コンストラクタに直接名前を付けずに、名前ではなく位置で引数を渡すと便利な場合があります。例えば、様々な似たような構造体タイプを定義することで、ドメイン概念を分離しておくことができますが、コードを読む際にはそれらを実質的にタプルとして扱う方が自然です。このような文脈では、引数を角括弧 {lit}`⟨` と {lit}`⟩` で囲むことができます。{anchorName pointBraces}`Point` は {anchorTerm pointPos}`⟨1, 2⟩` と書くことができます。ここで注意点です！この括弧は小なり記号 {lit}`<` と大なり記号 {lit}`>` のように見えますが、これらの括弧は違うものです。それぞれ {lit}`\<` と {lit}`\>` で入力できます。

:::paragraph
名前付きコンストラクタ引数の波括弧表記と同様に、この位置指定構文は、Lean が構造体の型を決定できるコンテキストでのみ使用できます。その型は、型注釈やプログラム内の他の型情報から決定されます。例えば、{anchorTerm pointPosEvalNoType}`#eval ⟨1, 2⟩` は以下のエラーを返します：

```anchorError pointPosEvalNoType
Invalid `⟨...⟩` notation: The expected type of this term could not be determined
```

このエラーは、利用可能な型情報がないために発生します。例えば、{anchorTerm pointPosWithType}`#eval (⟨1, 2⟩ : Point)` のような注釈を追加することで問題は解決します：

```anchorInfo pointPosWithType
{ x := 1.000000, y := 2.000000 }
```

:::

# 文字列への内挿
%%%
tag := "string-interpolation"
%%%

:::paragraph
Leanでは、文字列の先頭に {kw}`s!` を付けると_内挿_が発動し、文字列内の波括弧に含まれる式がその値に置き換えられます。これはPythonの {python}`f` 文字列や、C#の {CSharp}`$` 接頭辞付き文字列に似ています。例えば、

```anchor interpolation
#eval s!"three fives is {NewNamespace.triple 5}"
```

は以下を出力します

```anchorInfo interpolation
"three fives is 15"
```

:::

:::paragraph
すべての式を文字列に内挿できるわけではありません。例えば、関数を内挿しようとするとエラーになります。

```anchor interpolationOops
#check s!"three fives is {NewNamespace.triple}"
```

はエラーを出します

```anchorError interpolationOops
failed to synthesize instance of type class
  ToString (Nat → Nat)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

これは、関数を文字列に変換する標準的な方法がないからです。コンパイラは、さまざまな型の式を評価した結果を表示する方法を記述したテーブルを保持しています。それと同様に、さまざまな型の値を文字列に変換する方法を記述したテーブルも保持しています。{lit}`failed to synthesize instance` というメッセージは Lean コンパイラがこのテーブルの中から指定された型の要素を見つけられなかったことを意味します。この仕組みや、テーブルに新しい要素を追加する方法については、{ref "type-classes"}[型クラス] の章でより詳しく説明します。
:::
