module
public import VersoManual
import FPLean.Examples



open Verso.Genre Manual
open Verso Code External

open FPLean

example_module Examples.Intro

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Intro"

#doc (Manual) "データ型とパターン" =>
%%%
tag := "datatypes-and-patterns"
file := "Datatypes-and-Patterns"
%%%

構造体を使用すれば、複数の独立したデータをひとまとまりにしてまったく新しい型をつくることができます。値の集まりをグループ化する構造体のような型は_直積型_(product types)と呼ばれます。ただし、多くのドメイン概念は構造体として自然に表現できません。例えば、アプリケーションによっては、ドキュメントの所有者であるユーザー、ドキュメントを編集できるユーザー、ドキュメントの閲覧しかできないユーザーなどユーザーのアクセス権限を追う必要があるかもしれません。電卓であれば、加算、減算、乗算のような二項演算子があります。構造体で複数の選択肢を表現する簡単な方法はありません。

同様に、構造体は決まったフィールドの集まりを追跡する優れた方法ですが、多くのアプリケーションでは任意個の要素を含むことができるデータが必要です。ツリーやリストなどの古典的なデータ構造のほとんどは再帰的な構造を持っています。リストの先頭を除いた部分自体がリストになっていますし、二分木の左右の枝自体が二分木です。前述の電卓の例でいえば、式の構造自体が再帰的です。例えば、加算式内の足される式自体が乗算式であることがあります。

選択することができるデータ型は_直和型_(sum types)と呼ばれ、それ自体のインスタンスを含めることができるデータ型は_再帰データ型_(recursive datatypes)と呼ばれます。再帰直和型は、それらに関する文を証明するために数学的帰納法を使用できるため、_帰納的データ型_(inductive datatypes)と呼ばれます。プログラミングの際、帰納的データ型はパターンマッチングと再帰関数を通じて使用されます。

:::paragraph
標準ライブラリでは、組み込み型の多くは実際には帰納的データ型です。例えば、{anchorName Bool}`Bool` は帰納的データ型です。

```anchor Bool
inductive Bool where
  | false : Bool
  | true : Bool
```

この定義には2つの主要な部分があります。初めの行は新しい型の名前({anchorName Bool}`Bool`)を提供し、残りの行はそれぞれコンストラクタを記述します。構造体のコンストラクタと同様、帰納的データ型のコンストラクタは、任意の初期化コードやバリデーションコードを挿入する場所ではなく、単なる他のデータのレシーバおよびコンテナにすぎません。構造体とは異なり、帰納的データ型は複数のコンストラクタを持つ可能性があります。今の例では、{anchorName Bool}`true` と {anchorName Bool}`false` という2つのコンストラクタがあり、どちらも引数を取りません。構造体宣言がそのフィールドの名前を、宣言された型と同名の名前空間に配置するのと同様に、帰納的データ型はそのコンストラクタの名前を名前空間に配置します。Lean 標準ライブラリでは、{anchorName BoolNames}`true` と {anchorName BoolNames}`false` はこの名前空間から再エクスポートされるため、それぞれ {anchorName BoolNames}`Bool.true` と {anchorName BoolNames}`Bool.false` としてではなく、単独で記述できます。
:::

:::paragraph
データモデリングの観点から見ると、帰納的データ型が使用される場面の多くは、他の言語における抽象クラスが使用される場面と同じです。C# や Java のような言語では、同様の {anchorName Bool}`Bool` の定義を書くことができます。
```CSharp
abstract class Bool {}
class True : Bool {}
class False : Bool {}
```
ただし、これらの表現の詳細はかなり異なります。特に、各非抽象クラスは、新しい型と新しいデータ割り当て方法の両方を作成します。オブジェクト指向の例では、{CSharp}`True` と {CSharp}`False` は両方とも {CSharp}`Bool` よりも具体的な型ですが、Leanでの定義では新しい型 {anchorName Bool}`Bool` のみが導入されます。
:::

非負整数の型 {anchorName Nat}`Nat` は帰納的データ型です。

```anchor Nat
inductive Nat where
  | zero : Nat
  | succ (n : Nat) : Nat
```

Here, {anchorName NatNames}`zero` represents 0, while {anchorName NatNames}`succ` represents the successor of some other number.
The {anchorName Nat}`Nat` mentioned in {anchorName NatNames}`succ`'s declaration is the very type {anchorName Nat}`Nat` that is in the process of being defined.
_Successor_ means “one greater than”, so the successor of five is six and the successor of 32,185 is 32,186.
Using this definition, {anchorEvalStep four 1}`4` is represented as {anchorEvalStep four 0}`Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))`.
This definition is almost like the definition of {anchorName even}`Bool` with slightly different names.
The only real difference is that {anchorName NatNames}`succ` is followed by {anchorTerm Nat}`(n : Nat)`, which specifies that the constructor {anchorName NatNames}`succ` takes an argument of type {anchorName Nat}`Nat` which happens to be named {anchorName Nat}`n`.
The names {anchorName NatNames}`zero` and {anchorName NatNames}`succ` are in a namespace named after their type, so they must be referred to as {anchorName NatNames}`Nat.zero` and {anchorName NatNames}`Nat.succ`, respectively.

{anchorName Nat}`n` などの引数名は、Lean のエラーメッセージや数学で証明を行うときに提供されるフィードバックに出現することがあります。Lean には、引数を名前で指定するためのオプションの構文もあります。ただし、引数名が API に占める部分はあまり大きくないため、一般に引数名の選択は構造体のフィールド名の選択ほど重要ではありません。

C# または Java では、{CSharp}`Nat` は次のように定義できます:
```CSharp
abstract class Nat {}
class Zero : Nat {}
class Succ : Nat {
    public Nat n;
    public Succ(Nat pred) {
        n = pred;
    }
}
```
以前の {anchorName Bool}`Bool` の例と同様に、これは対応する Lean での定義よりも多くの型を定義します。さらにこの例は、Lean のデータ型コンストラクタが、C# や Java のコンストラクタというよりも抽象クラスのサブクラスに近いことを示唆しています。これは、ここで示されているコンストラクタには、初期化時に実行されるコードが含まれているためです。

直和型は、TypeScript で文字列タグを使用して判別共用体(discriminated unions)を実装することにも似ています。TypeScript では、{typescript}`Nat` は次のように定義できます。
```typescript
interface Zero {
    tag: "zero";
}

interface Succ {
    tag: "succ";
    predecessor: Nat;
}

type Nat = Zero | Succ;
```
C# や Java と同様に、{typescript}`Zero` と {typescript}`Succ` はそれぞれ独立した型であるため、この実装では Lean よりも多くの型が含まれることになります。また、Lean のコンストラクタが中身を識別するタグを含む JavaScript または TypeScript のオブジェクトに対応することも示しています。

# パターンマッチング
%%%
tag := "pattern-matching"
%%%

多くの言語では、この種のデータは、最初に instance-of 演算子を使用してどのサブクラスを受け取ったかを確認し、次に与えられたサブクラスで使用可能なフィールドの値を読み取るというように使用されます。instance-of によるチェックは実行するコードを決定し、フィールド自体がデータを提供しながら、このコードで必要なデータが利用可能であることを確認します。Lean では、これらの目的は両方とも_パターンマッチング_によって同時に達成されます。

An example of a function that uses pattern matching is {anchorName isZero}`isZero`, which is a function that returns {anchorName isZero}`true` when its argument is {anchorName isZero}`Nat.zero`, or false otherwise.

```anchor isZero
def isZero (n : Nat) : Bool :=
  match n with
  | Nat.zero => true
  | Nat.succ k => false
```

{kw}`match` 式には、デストラクトのために関数の引数 {anchorName isZero}`n` が与えられます。{anchorName isZero}`n` がコンストラクタ {anchorName isZero}`Nat.zero` からくる場合、マッチパターンの最初の分岐が選択され、結果は{anchorName isZero}`true` になります。{anchorName isZero}`n` がコンストラクタ {anchorName isZero}`Nat.succ` からくる場合、2番目の分岐が選択され、結果は {anchorName isZero}`false` になります。

:::paragraph
Step-by-step, evaluation of {anchorEvalStep isZeroZeroSteps 0}`isZero Nat.zero` proceeds as follows:

```anchorEvalSteps  isZeroZeroSteps
isZero Nat.zero
===>
match Nat.zero with
| Nat.zero => true
| Nat.succ k => false
===>
true
```
:::

:::paragraph
Evaluation of {anchorEvalStep isZeroFiveSteps 0}`isZero 5` proceeds similarly:

```anchorEvalSteps  isZeroFiveSteps
isZero 5
===>
isZero (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))))
===>
match Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))) with
| Nat.zero => true
| Nat.succ k => false
===>
false
```
:::

The {anchorName isZero}`k` in the second branch of the pattern in {anchorName isZero}`isZero` is not decorative.
It makes the {anchorName isZero}`Nat` that is the argument to {anchorName isZero}`Nat.succ` visible, with the provided name.
That smaller number can then be used to compute the final result of the expression.


:::paragraph
Just as the successor of some number $`n` is one greater than $`n` (that is, $`n + 1`), the predecessor of a number is one less than it.
If {anchorName pred}`pred` is a function that finds the predecessor of a {anchorName pred}`Nat`, then it should be the case that the following examples find the expected result:

```anchor  predFive
#eval pred 5
```

```anchorInfo predFive
4
```

```anchor predBig
#eval pred 839
```

```anchorInfo predBig
838
```
:::

:::paragraph
Because {anchorName Nat}`Nat` cannot represent negative numbers, {anchorName NatNames}`Nat.zero` is a bit of a conundrum.
Usually, when working with {anchorName Nat}`Nat`, operators that would ordinarily produce a negative number are redefined to produce {anchorName NatNames}`zero` itself:

```anchor predZero
#eval pred 0
```
```anchorInfo predZero
0
```
:::


{anchorName pred}`Nat` の前者関数を作る最初のステップは、与えられた数を作るためにどのコンストラクタが使用されたかを確認することです。それが {anchorName pred}`Nat.zero` だった場合、結果は {anchorName pred}`Nat.zero` になります。それが {anchorName pred}`Nat.succ` だった場合、その下の {anchorName plus}`Nat` を参照するために名前 {anchorName pred}`k` が使用されます。そして、この {anchorName pred}`Nat` が求めたかった前者であるため、{anchorName pred}`Nat.succ` 分岐の結果は {anchorName pred}`k` になります。

```anchor pred
def pred (n : Nat) : Nat :=
  match n with
  | Nat.zero => Nat.zero
  | Nat.succ k => k
```

:::paragraph
この関数を {anchorTerm predFiveSteps}`5` に適用すると、次の手順が出てきます。

```anchorEvalSteps  predFiveSteps
pred 5
===>
pred (Nat.succ 4)
===>
match Nat.succ 4 with
| Nat.zero => Nat.zero
| Nat.succ k => k
===>
4
```
:::

:::paragraph
Pattern matching can be used with structures as well as with sum types.
For instance, a function that extracts the third dimension from a {anchorName depth}`Point3D` can be written as follows:

```anchor depth
def depth (p : Point3D) : Float :=
  match p with
  | { x:= h, y := w, z := d } => d
```

In this case, it would have been much simpler to just use the {anchorName fragments}`Point3D.z` accessor, but structure patterns are occasionally the simplest way to write a function.
:::

# 再帰関数
%%%
tag := "recursive-functions"
%%%

定義しようとしている名前を参照する定義は、_再帰的定義_(recursive definitions)と呼ばれます。帰納的データ型は再帰的に書くことができます。実際、{anchorName Nat}`succ` は別の{anchorName Nat}`Nat` を要求するため、{anchorName Nat}`Nat` はそのようなデータ型の例です。再帰データ型は、いくらでも大きなデータを表すことができます。制限は使用可能なメモリなどの技術的要因だけです。データ型の定義時に自然数ごとに1つのコンストラクターを書き下すのが不可能であるのと同じく、可能なすべてのパターンマッチのケースを書き出すことも不可能です。

:::paragraph
Recursive datatypes are nicely complemented by recursive functions.
A simple recursive function over {anchorName even}`Nat` checks whether its argument is even.
In this case, {anchorName even}`Nat.zero` is even.
Non-recursive branches of the code like this one are called _base cases_.
The successor of an odd number is even, and the successor of an even number is odd.
This means that a number built with {anchorName even}`Nat.succ` is even if and only if its argument is not even.

```anchor even
def even (n : Nat) : Bool :=
  match n with
  | Nat.zero => true
  | Nat.succ k => not (even k)
```

:::


This pattern of thought is typical for writing recursive functions on {anchorName even}`Nat`.
First, identify what to do for {anchorName even}`Nat.zero`.
Then, determine how to transform a result for an arbitrary {anchorName even}`Nat` into a result for its successor, and apply this transformation to the result of the recursive call.
This pattern is called _structural recursion_.

:::paragraph
多くの言語とは異なり、Lean はデフォルトで、すべての再帰関数が最終的に基本ケースに到達することを保証します。プログラミングの観点から見ると、これにより偶発的な無限ループが排除されます。ただし、この機能は定理証明で特に重要です。定理証明では、無限ループが大きな問題を引き起こすからです。たとえば、Lean は同じ数に対して再帰的に自身を呼び出そうとするバージョンの {anchorName even}`even` は受け入れません。

```anchor evenLoops
def evenLoops (n : Nat) : Bool :=
  match n with
  | Nat.zero => true
  | Nat.succ k => not (evenLoops n)
```
エラーメッセージには、再帰関数が常に基本ケースに到達するかどうかを(実際到達しないが故に) Lean が判断できなかったと書かれています。

```anchorError evenLoops
fail to show termination for
  evenLoops
with errors
failed to infer structural recursion:
Not considering parameter n of evenLoops:
  it is unchanged in the recursive calls
no parameters suitable for structural recursion

well-founded recursion cannot be used, `evenLoops` does not take any (non-fixed) arguments
```

:::

:::paragraph
Even though addition takes two arguments, only one of them needs to be inspected.
To add zero to a number $`n`, just return $`n`.
To add the successor of $`k` to $`n`, take the successor of the result of adding $`k` to $`n`.

```anchor plus
def plus (n : Nat) (k : Nat) : Nat :=
  match k with
  | Nat.zero => n
  | Nat.succ k' => Nat.succ (plus n k')
```

:::

:::paragraph
In the definition of {anchorName plus}`plus`, the name {anchorName plus}`k'` is chosen to indicate that it is connected to, but not identical with, the argument {anchorName plus}`k`.
For instance, walking through the evaluation of {anchorEvalStep plusThreeTwo 0}`plus 3 2` yields the following steps:

```anchorEvalSteps  plusThreeTwo
plus 3 2
===>
plus 3 (Nat.succ (Nat.succ Nat.zero))
===>
match Nat.succ (Nat.succ Nat.zero) with
| Nat.zero => 3
| Nat.succ k' => Nat.succ (plus 3 k')
===>
Nat.succ (plus 3 (Nat.succ Nat.zero))
===>
Nat.succ (match Nat.succ Nat.zero with
| Nat.zero => 3
| Nat.succ k' => Nat.succ (plus 3 k'))
===>
Nat.succ (Nat.succ (plus 3 Nat.zero))
===>
Nat.succ (Nat.succ (match Nat.zero with
| Nat.zero => 3
| Nat.succ k' => Nat.succ (plus 3 k')))
===>
Nat.succ (Nat.succ 3)
===>
5
```
:::

:::paragraph
One way to think about addition is that $`n + k` applies {anchorName times}`Nat.succ` $`k` times to $`n`.
Similarly, multiplication $`n × k` adds $`n` to itself $`k` times and subtraction $`n - k` takes $`n`'s predecessor $`k` times.

```anchor times
def times (n : Nat) (k : Nat) : Nat :=
  match k with
  | Nat.zero => Nat.zero
  | Nat.succ k' => plus n (times n k')
```

```anchor minus
def minus (n : Nat) (k : Nat) : Nat :=
  match k with
  | Nat.zero => n
  | Nat.succ k' => pred (minus n k')
```

:::

:::paragraph
すべての関数が構造的再帰を使用して簡単に記述できるわけではありません。加算は {anchorName plus}`Nat.succ` の反復、乗算は加算の反復、減算は前者関数の反復として理解できるので、除算は減算の反復として実装可能であることが示唆されます。この場合、分子が除数より小さい場合、結果はゼロになります。それ以外の場合、結果は「分子から除数を引いた値を除数で除算したもの」の後者になります。

```anchor div
def div (n : Nat) (k : Nat) : Nat :=
  if n < k then
    0
  else Nat.succ (div (n - k) k)
```
:::

:::paragraph
2番目の引数が {anchorTerm div}`0` でない限り、このプログラムは常に基本ケースに向かって進むため、終了します。しかし、「ゼロに対する返り値を記述し、より小さい {anchorName div}`Nat` での結果をその後続の結果に変換するパターン」に従っていないため、構造的再帰ではありません。特に、関数の再帰呼び出しは、入力コンストラクタの引数ではなく、別の関数呼び出し(今回であれば引き算)の結果に適用されます。したがって、Lean は次のメッセージを表示してこの関数を拒否します。

```anchorError div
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

このメッセージは、{anchorName div}`div` の再帰が停止することを手動で証明する必要があると言っています。このトピックについては、{ref "division-as-iterated-subtraction"}[最終章]で説明します。
:::
