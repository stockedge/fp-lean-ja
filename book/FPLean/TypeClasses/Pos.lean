module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Classes"

set_option pp.rawOnError true

#doc (Manual) "正の整数" =>
%%%
tag := "positive-numbers"
file := "Positive-Numbers"
%%%

数値を扱うプログラムの中には、正の整数だけが意味を持つものもあります。例えば、コンパイラとインタプリタは通常、ソースコードの位置に対して1つの行番号と列番号によるインデックスを使用します。また、空でないリストのみを表すデータ型では、長さが0であると言ってくることはありません。このようなケースに対して自然数に依存して数値が0でないことをいちいちチェックしてコードを汚くしてしまうよりも、正の数だけを表すデータ型を設計する方が便利です。

正の数を表現する1つの方法は、{anchorTerm Nat.zero}`zero` の代わりに {anchorTerm Pos}`one` を基本とすることを除けば、{anchorTerm chapterIntro}`Nat` によく似ています：

```anchor Pos
inductive Pos : Type where
  | one : Pos
  | succ : Pos → Pos
```
このデータ型で意図した値の集合を正しく表すことができますが、使い勝手はあまりよくありません。例えば、数値リテラルを使おうとするとエラーになります：
```anchor sevenOops
def seven : Pos := 7
```
```anchorError sevenOops
failed to synthesize instance of type class
  OfNat Pos 7
numerals are polymorphic in Lean, but the numeral `7` cannot be used in a context where the expected type is
  Pos
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
上記の代わりにコンストラクタを直接使わなければなりません：
```anchor seven
def seven : Pos :=
  Pos.succ (Pos.succ (Pos.succ (Pos.succ (Pos.succ (Pos.succ Pos.one)))))
```

同じように、足し算と掛け算も簡単には使えません：
```anchor fourteenOops
def fourteen : Pos := seven + seven
```
```anchorError fourteenOops
failed to synthesize instance of type class
  HAdd Pos Pos ?m.3

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
```anchor fortyNineOops
def fortyNine : Pos := seven * seven
```
```anchorError fortyNineOops
failed to synthesize instance of type class
  HMul Pos Pos ?m.3

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

これらのエラーメッセージはどれも {lit}`failed to synthesize` から始まっています。これは実装されていないオーバーロードされた操作によるエラーであることを示し、実装しなければならない型クラスが記述されています。

# クラスとインスタンス
%%%
tag := "classes-and-instances"
%%%

型クラスの構成要素は名前、いくつかのパラメータ、そして {deftech}_メソッド_（methods）の集まりです。パラメータはオーバーロード可能な演算の対象となる型を、メソッドはオーバーロード可能な演算の名前と型シグネチャを表します。ここでもまたオブジェクト指向言語との用語の衝突があります。オブジェクト指向プログラミングでは、メソッドは基本的にメモリ上の特定のオブジェクトに接続され、そのオブジェクトのプライベート状態に特別にアクセスできる関数のことです。オブジェクトの操作はこうしたメソッドを通じて行われます。一方 Lean では、「メソッド」という用語はオーバーロード可能なものとして宣言された演算を指します。そこにはオブジェクトや値、プライベートのフィールドへの特別な接続は関係しません。

足し算をオーバーロードする1つの方法は、足し算メソッド {anchorName Plus}`plus` を備えた {anchorName Plus}`Plus` という型クラスを定義することです。ひとたび {anchorTerm chapterIntro}`Nat` に対する {anchorTerm Plus}`Plus` のインスタンスが定義されると、 {anchorName plusNatFiveThree}`Plus.plus` を使って2つの {anchorTerm chapterIntro}`Nat` を足すことができるようになります：
```anchor plusNatFiveThree
#eval Plus.plus 5 3
```
```anchorInfo plusNatFiveThree
8
```
他の型についてもインスタンスを追加していくことたびに、{anchorName plusNatFiveThree}`Plus.plus` の引数に取れる型が増えていきます。

以下の型クラスの宣言では、{anchorName Plus}`Plus` がクラス名、{anchorTerm Plus}`α : Type` が唯一の引数、{anchorTerm Plus}`plus : α → α → α` が唯一のメソッドです：

```anchor Plus
class Plus (α : Type) where
  plus : α → α → α
```
この宣言は、型クラス {anchorName Plus}`Plus` が存在し、型 {anchorName Plus}`α` に対して演算をオーバーロードすることを意味しています。特に、2つの {anchorName Plus}`α` を受け取って {anchorName Plus}`α` を返す {anchorName Plus}`plus` という演算が1つだけ存在します。

型が第一級であるように、型クラスも第一級です。特に、型クラスは別の種類の型です。{anchorTerm PlusType}`Plus` の型は {anchorTerm PlusType}`Type → Type` です。なぜなら、これは型（ {anchorName Plus}`α` ）を引数に取り、{anchorName Plus}`α` に対する {anchorName Plus}`Plus` の演算のオーバーロードを記述する新しい型を生成するからです。


{anchorName PlusNat}`plus` を特定の型にオーバーロードするには以下のようにインスタンスを書く必要があります：

```anchor PlusNat
instance : Plus Nat where
  plus := Nat.add
```
{anchorTerm PlusNat}`instance` の後のコロンは、{anchorTerm PlusNat}`Plus Nat` が実際に型であることを示しています。クラス {anchorName Plus}`Plus` の各メソッドには {anchorTerm PlusNat}`:=` を使って値を代入します。今回の場合、メソッドは {anchorName PlusNat}`plus` だけです。

デフォルトでは、各クラスのメソッドは型クラスと同じ名前の名前空間に定義されます。名前空間を {anchorTerm openPlus}`open` することで、利用者がメソッドの前にクラス名を入力する必要がなくなるため便利です。{kw}`open` コマンドの中で使われている括弧は、名前空間から指定された名前にのみアクセスできるようにすることを示します：

```anchor openPlus
open Plus (plus)
```
```anchor plusNatFiveThreeAgain
#eval plus 5 3
```
```anchorInfo plusNatFiveThreeAgain
8
```

{anchorName PlusPos}`Pos` の足し算の関数と {anchorTerm PlusPos}`Plus Pos` のインスタンスを定義することで、 {anchorName PlusPos}`plus` を使って {anchorTerm chapterIntro}`Nat` の値に対してだけでなく、{anchorName PlusPos}`Pos` の値に対しても足し算をすることができます：

```anchor PlusPos
def Pos.plus : Pos → Pos → Pos
  | Pos.one, k => Pos.succ k
  | Pos.succ n, k => Pos.succ (n.plus k)

instance : Plus Pos where
  plus := Pos.plus

def fourteen : Pos := plus seven seven
```

ここでまだ {anchorTerm PlusFloat}`Plus Float` のインスタンスがないので、 {anchorName plusFloatFail}`plus` を使って2つの浮動小数点数を足そうとするとおなじみのメッセージが出て失敗します：
```anchor plusFloatFail
#eval plus 5.2 917.25861
```
```anchorError plusFloatFail
failed to synthesize instance of type class
  Plus Float

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
これらのエラーはLeanが指定された型クラスのインスタンスを見つけられなかったことを意味します。

# オーバーロードされた足し算
%%%
tag := "overloaded-addition"
%%%

Lean の組み込みの足し算の演算子は、{anchorName chapterIntro}`HAdd` と呼ばれる型クラスの糖衣構文であり、加算の2つの引き数が異なる型を持つことを柔軟に許可しています。{anchorName chapterIntro}`HAdd` は heterogeneous addition の略です。例えば、{anchorName chapterIntro}`HAdd` のインスタンスは {anchorName fiveZeros}`Float` に {anchorName chapterIntro}`Nat` を加えて新しい {anchorName fiveZeros}`Float` の値を出力できるように定義されています。プログラマが {anchorTerm plusDesugar}`x + y` と書くと、 {anchorTerm plusDesugar}`HAdd.hAdd x y` という意味に解釈されます。

{anchorName chapterIntro}`HAdd` の汎用性の全貌の理解は {ref "out-params"}[この章の別の節] で説明する機能を学んでからになりますが、そこまで要求せずに、引数の型を混在させない {anchorName AddPos}`Add` というより単純な型クラスも存在します。Leanのライブラリは両方の引数が同じ型である {anchorName chapterIntro}`HAdd` のインスタンスを検索した時に {anchorName AddPos}`Add` のインスタンスが選ばれるように設定されています。

{anchorTerm AddPos}`Add Pos` のインスタンスを定義することで、{anchorTerm AddPos}`Pos` の値を通常の足し算の記法で使うことができるようになります：

```anchor AddPos
instance : Add Pos where
  add := Pos.plus
```
```anchor betterFourteen
def fourteen : Pos := seven + seven
```

# 文字列への変換
%%%
tag := "conversion-to-strings"
%%%

便利な組み込みのクラスとして他には {anchorName UglyToStringPos}`ToString` というものがあります。{anchorName UglyToStringPos}`ToString` のインスタンスは、与えられた型の値を文字列に変換する標準的な方法を提供します。例えば、{anchorName UglyToStringPos}`ToString` のインスタンスは文字列中に値を内挿する場合に使用され、 {ref "running-a-program"}[{anchorName readFile}`IO` の説明の最初] で使用されている {anchorName printlnType}`IO.println` 関数が値をどのように表示するかを決定します。

{anchorName Pos}`Pos` を {anchorName readFile}`String` に変換する方法の一例として、その内部構造を明らかにするというものがあります。以下の関数 {anchorName posToStringStructure}`posToString` は {anchorName posToStringStructure}`Pos.succ` の使用を括弧で囲むかどうかを決定する {anchorName posToStringStructure}`Bool` を受け取っています。この値は、最初の関数呼び出しでは {anchorName CoeBoolProp}`true`、すべての再帰呼び出しでは {anchorName posToStringStructure}`false` にする必要があります。

```anchor posToStringStructure
def posToString (atTop : Bool) (p : Pos) : String :=
  let paren s := if atTop then s else "(" ++ s ++ ")"
  match p with
  | Pos.one => "Pos.one"
  | Pos.succ n => paren s!"Pos.succ {posToString false n}"
```
この関数を {anchorName UglyToStringPos}`ToString` のインスタンスに使うと以下のようになります：

```anchor UglyToStringPos
instance : ToString Pos where
  toString := posToString true
```
こうすることでいささか過剰ですが、有益な出力が得られます：
```anchor sevenLong
#eval s!"There are {seven}"
```
```anchorInfo sevenLong
"There are Pos.succ (Pos.succ (Pos.succ (Pos.succ (Pos.succ (Pos.succ Pos.one)))))"
```

一方で、すべての正の整数には対応する {anchorTerm chapterIntro}`Nat` があります。これを {anchorTerm chapterIntro}`Nat` に変換し、{anchorTerm chapterIntro}`ToString Nat` インスタンス（つまり、{anchorTerm chapterIntro}`Nat` に対する {anchorName UglyToStringPos}`ToString` のオーバーロード）を使用することで、より短い出力を生成することができます：

```anchor posToNat
def Pos.toNat : Pos → Nat
  | Pos.one => 1
  | Pos.succ n => n.toNat + 1
```
```anchor PosToStringNat
instance : ToString Pos where
  toString x := toString (x.toNat)
```
```anchor sevenShort
#eval s!"There are {seven}"
```
```anchorInfo sevenShort
"There are 7"
```
複数のインスタンスが定義されている場合、一番最後に定義したものが優先されます。さらに、ある型が {anchorName UglyToStringPos}`ToString` インスタンスを持っている場合、その型の結果を {kw}`#eval` で表示するために使用されるため、{anchorTerm sevenEvalStr}`#eval seven` は {anchorInfo sevenEvalStr}`7` を出力します。

# オーバーロードされた掛け算
%%%
tag := "overloaded-multiplication"
%%%

掛け算について、{anchorName MulPPoint}`HMul` という型クラスがあり、{anchorName chapterIntro}`HAdd` と同じように引数の型を混ぜることができます。ちょうど {anchorTerm plusDesugar}`x + y` が {anchorTerm plusDesugar}[`HAdd.hAdd x y`] と解釈されるように、{anchorTerm timesDesugar}`x * y` は {anchorTerm timesDesugar}`HMul.hMul x y` と解釈されます。同じ型を持つ2つの引数の掛け算で一般的なケースでは {anchorName PosMul}`Mul` インスタンスで十分です。

{anchorTerm PosMul}`Mul` のインスタンスを定義することで通常の掛け算の構文を {anchorName PosMul}`Pos` に対して使うことができます：

```anchor PosMul
def Pos.mul : Pos → Pos → Pos
  | Pos.one, k => k
  | Pos.succ n, k => n.mul k + k

instance : Mul Pos where
  mul := Pos.mul
```
インスタンスのおかげで、掛け算は意図通りに実行されます：
```anchor muls
#eval [seven * Pos.one,
       seven * seven,
       Pos.succ Pos.one * seven]
```
```anchorInfo muls
[7, 49, 14]
```

# 数値リテラル
%%%
tag := "literal-numbers"
%%%

正の整数の値を宣言するにあたり、コンストラクタの列をずらずら書き出すのはかなり不便です。この問題を回避する一つの方法は、{anchorTerm chapterIntro}`Nat` を {anchorName Pos}`Pos` に変換する関数を提供することでしょう。しかし、この方法には欠点があります。まず、{anchorName PosMul}`Pos` は {anchorTerm nats}`0` を表すことができないため、結果として関数は {anchorTerm chapterIntro}`Nat` を大きい値に変換するか、戻り値の型を {anchorTerm PosStuff}`Option Pos` となります。どちらもユーザにとってあまり使いやすいものではありません。第二に、関数を明示的に呼び出す必要があるため、正の整数を使用するプログラムは {anchorTerm chapterIntro}`Nat` を使用するプログラムよりもはるかに書きにくくなります。正確な型と便利なAPIの間にトレードオフがあるということは、その型が有用でなくなることを意味します。

数値リテラルのオーバーロードには、{anchorName Zero}`Zero`、{anchorName One}`One`、および {anchorName OfNat}`OfNat` の3つの型クラスが使われます。多くの型には {anchorTerm nats}`0` で自然に書ける値があるため、{anchorName Zero}`Zero` クラスを使うとこれらの特定の値を上書きできます。このクラスは次のように定義されます。

```anchor Zero
class Zero (α : Type) where
  zero : α
```
{anchorTerm nats}`0` は正の数ではないため、{anchorTerm PosStuff}`Zero Pos` のインスタンスは存在すべきではありません。

同様に、多くの型には {anchorTerm nats}`1` で自然に書ける値があります。{anchorName One}`One` クラスを使うとこれらを上書きできます。
```anchor One
class One (α : Type) where
  one : α
```
{anchorTerm OnePos}`One Pos` のインスタンスは理にかなっています。
```anchor OnePos
instance : One Pos where
  one := Pos.one
```
このインスタンスを使って、{anchorTerm OnePos}`Pos.one` に対して {anchorTerm onePos}`1` を使うことができます：
```anchor onePos
#eval (1 : Pos)
```
```anchorInfo onePos
1
```

Leanでは、自然数のリテラルは {anchorName OfNat}`OfNat` という型クラスを使って解釈されます：

```anchor OfNat
class OfNat (α : Type) (_ : Nat) where
  ofNat : α
```
この型クラスは2つの引数を取ります： {anchorTerm OfNat}`α` は自然数をオーバーロードする型であり、無名の {anchorTerm chapterIntro}`Nat` 引数は実際にプログラムで利用する際に遭遇する数値リテラルです。そして {anchorName OfNat}`ofNat` メソッドが数値リテラルの値として使用されます。このクラスには {anchorTerm chapterIntro}`Nat` 引数が含まれるため、その数値が対象の型において意味を持つものに対してのインスタンスのみを定義することが可能になります。

{anchorTerm OfNat}`OfNat` は型クラスの引数が型である必要がないことの一例です。Lean の型は関数の引数として渡したり、{kw}`def` や {kw}`abbrev` で定義を与えることができる第一級としての言語の構成員です。そのため、柔軟性の低い言語では許されないような位置で型以外の引数を妨げるような障壁はありません。この柔軟性によって、特定の型だけでなく、特定の値に対してもオーバーロードされた演算を提供することができます。さらに、この柔軟性によって、Lean の標準ライブラリでは {anchorTerm ListSum}`OfNat α 0` のインスタンスがあればいつでも {anchorTerm ListSumZ}`Zero α` のインスタンスを用意できます。その逆も可能です。同様に、{anchorTerm OneExamples}`One α` のインスタンスがあれば {anchorTerm OneExamples}`OfNat α 1` のインスタンスも得られます。{anchorTerm OneExamples}`OfNat α 1` のインスタンスがあれば {anchorTerm OneExamples}`One α` のインスタンスが得られるのも同様です。

4未満の自然数を表す直和型は次のように定義できます：

```anchor LT4
inductive LT4 where
  | zero
  | one
  | two
  | three
```
この型に対して_どんな_数値リテラルでも使えるようにするのは意味がありませんが、4未満の数に限れば明らかに意味があります：

```anchor LT4ofNat
instance : OfNat LT4 0 where
  ofNat := LT4.zero

instance : OfNat LT4 1 where
  ofNat := LT4.one

instance : OfNat LT4 2 where
  ofNat := LT4.two

instance : OfNat LT4 3 where
  ofNat := LT4.three
```
このインスタンスによって、以下の例が機能します：
```anchor LT4three
#eval (3 : LT4)
```
```anchorInfo LT4three
LT4.three
```
```anchor LT4zero
#eval (0 : LT4)
```
```anchorInfo LT4zero
LT4.zero
```
一方で範囲外のリテラルはちゃんと不許可となります：
```anchor LT4four
#eval (4 : LT4)
```
```anchorError LT4four
failed to synthesize instance of type class
  OfNat LT4 4
numerals are polymorphic in Lean, but the numeral `4` cannot be used in a context where the expected type is
  LT4
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

{anchorName PosMul}`Pos` の場合、{anchorTerm OfNat}`OfNat`インスタンスは {anchorName PosStuff}`Nat.zero` 以外の_すべての_ {anchorTerm chapterIntro}`Nat` に対して動作する必要があります。別の言い方をすると、すべての自然数 {anchorTerm posrec}`n` に対して、インスタンスは {anchorTerm posrec}`n + 1` に対して動作する必要があります。{anchorTerm posrec}`α` のような名前が自動的に関数の暗黙の引数になり、Leanがそれを埋めてくれるように、インスタンスも自動的に暗黙の引数を取ることができます。このインスタンスでは、引数 {anchorTerm OfNatPos}`n` は任意の {anchorTerm chapterIntro}`Nat` を表し、インスタンスは1つ大きい {anchorTerm chapterIntro}`Nat` に対して定義されます：

```anchor OfNatPos
instance : OfNat Pos (n + 1) where
  ofNat :=
    let rec natPlusOne : Nat → Pos
      | 0 => Pos.one
      | k + 1 => Pos.succ (natPlusOne k)
    natPlusOne n
```
{anchorTerm OfNatPos}`n` はユーザが書いた値より1小さい {anchorTerm chapterIntro}`Nat` を表すので、補助関数 {anchorName OfNatPos}`natPlusOne` は引数より1大きい {anchorName OfNatPos}`Pos` を返します。これにより、正の整数には自然数のリテラルを使用できますが、0には使用できません。

```anchor eight
def eight : Pos := 8
```
```anchor zeroBad
def zero : Pos := 0
```
```anchorError zeroBad
failed to synthesize instance of type class
  OfNat Pos 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Pos
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

# 演習問題
%%%
tag := "positive-numbers-exercises"
%%%

## 別の表現
%%%
tag := "positive-numbers-another-representation"
%%%

正の整数を表す別の方法として、{anchorTerm chapterIntro}`Nat` の対応する値の次の値を表すというものもあります。{anchorName PosStuff}`Pos` の定義を {anchorTerm chapterIntro}`Nat` を含む {anchorName AltPos}`succ` という名前のコンストラクタを持つ構造体に置き換えると以下のようになります：

```anchor AltPos
structure Pos where
  succ ::
  pred : Nat
```
このバージョンの {anchorName AltPos}`Pos` を便利にするために {moduleName}`Add` ・{moduleName}`Mul` ・{anchorName UglyToStringPos}`ToString` ・{moduleName}`OfNat` を定義してください。

## 偶数
%%%
tag := "even-numbers-ex"
%%%

偶数のみを表すデータ型を定義してください。またそれを便利に使えるように {moduleName}`Add` ・{moduleName}`Mul` ・{anchorName UglyToStringPos}`ToString` を定義してください。{moduleName}`OfNat` は{ref "tc-polymorphism"}[次の節]で紹介する機能を必要とします。

## HTTPリクエスト
%%%
tag := "http-request-ex"
%%%

HTTPリクエストはURIとHTTPバージョンとともに、{lit}`GET` や {lit}`POST` などのHTTPメソッドの識別子から始まります。HTTPメソッドのうち興味深いサブセットについてそれを表す帰納型と、HTTPレスポンスを表す構造体を定義してください。レスポンスには {anchorName UglyToStringPos}`ToString` インスタンスを持たせ、デバッグできるようにしてください。型クラスを使用して各HTTPメソッドに異なる {moduleName}`IO` アクションを関連付け、{moduleName}`IO` アクションで各メソッドを呼び出して結果を表示するテストハーネスを書いてください。
