module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Monads.Class"

#doc (Manual) "例：モナドにおける算術" =>
%%%
tag := "monads-arithmetic-example"
file := "Example___-Arithmetic-in-Monads"
%%%

モナドは副作用のない言語で副作用のあるプログラムをエンコードする手段です。この事実を以って、純粋関数型言語で普通のプログラムを書くために大変面倒な手続きを踏まなければならないために、純粋関数型プログラムには重要なものが欠けていると認めているようなものだと考えるのは容易でしょう。しかし、{moduleName}`Monad` のAPIを使うことはプログラムに構文上のコストを課すことになる一方で2つの重要な利点をもたらします：
 1. プログラムはその型の中に、どの作用を使うか使うかについて表明しなければなりません。型シグネチャをざっと見ただけで、そのプログラムが何を受け入れ、何を返すかだけでなく、そのプログラムができることの_すべて_が記述されます。
 2. すべての言語で同じ作用が提供されているとは限りません。例えば、一部の言語だけが例外の機構を持ちます。他の言語には [Icon言語における複数値検索](https://www2.cs.arizona.edu/icon/) や、SchemeやRubyの継続などのようなユニークで独特な作用が存在します。モナドは_どんな_作用でもエンコードできるため、プログラマは言語開発者が提供する作用に囚われることなく与えられたアプリケーションに最適な作用を選ぶことができます。

さまざまなモナドで意味をもつプログラムの一例として、算術式の評価器があります。

# 算術式
%%%
tag := "monads-arithmetic-example-expr"
%%%

:::paragraph
算術式は整数値のリテラルか2つの式に適用されるプリミティブな二項演算子です。演算子は加算、減算、乗算、除算からなります：

```anchor ExprArith
inductive Expr (op : Type) where
  | const : Int → Expr op
  | prim : op → Expr op → Expr op → Expr op


inductive Arith where
  | plus
  | minus
  | times
  | div
```
:::

:::paragraph
{lit}`2 + 3` という式は以下のように表現されます：

```anchor twoPlusThree
open Expr in
open Arith in
def twoPlusThree : Expr Arith :=
  prim plus (const 2) (const 3)
```
また、{lit}`14 / (45 - 5 * 9)` は以下のように表現されます：
```anchor exampleArithExpr
open Expr in
open Arith in
def fourteenDivided : Expr Arith :=
  prim div (const 14)
    (prim minus (const 45)
      (prim times (const 5)
        (const 9)))
```
:::

# 式の評価
%%%
tag := "monads-arithmetic-example-eval"
%%%

:::paragraph
式の中に除算が含まれ、かつ0による除算は未定義であるため、評価には失敗の可能性があります。失敗の表現の手段の1つとして、{anchorName evaluateOptionCommingled}`Option` を使うことができます：

```anchor evaluateOptionCommingled
def evaluateOption : Expr Arith → Option Int
  | Expr.const i => pure i
  | Expr.prim p e1 e2 =>
    evaluateOption e1 >>= fun v1 =>
    evaluateOption e2 >>= fun v2 =>
    match p with
    | Arith.plus => pure (v1 + v2)
    | Arith.minus => pure (v1 - v2)
    | Arith.times => pure (v1 * v2)
    | Arith.div => if v2 == 0 then none else pure (v1 / v2)
```
:::

:::paragraph
この定義では {anchorTerm MonadOptionExcept}`Monad Option` のインスタンスを使用して、二項演算子の2つの分岐それぞれの評価による失敗を伝播します。しかし、この関数は部分式の評価と結果への二項演算子の適用という2つの関心事を混在させています。この状況は、この関数を2つの関数に分割することで改善することができます：

```anchor evaluateOptionSplit
def applyPrim : Arith → Int → Int → Option Int
  | Arith.plus, x, y => pure (x + y)
  | Arith.minus, x, y => pure (x - y)
  | Arith.times, x, y => pure (x * y)
  | Arith.div, x, y => if y == 0 then none else pure (x / y)

def evaluateOption : Expr Arith → Option Int
  | Expr.const i => pure i
  | Expr.prim p e1 e2 =>
    evaluateOption e1 >>= fun v1 =>
    evaluateOption e2 >>= fun v2 =>
    applyPrim p v1 v2
```
:::

:::paragraph
{anchorTerm fourteenDivOption}`#eval evaluateOption fourteenDivided` を実行すると期待通り {anchorInfo fourteenDivOption}`none` が出力されますが、これはあまり有用なエラーメッセージではありません。このコードは {anchorName MonadOptionExcept}`none` コンストラクタを明示的に扱う代わりに {lit}`>>=` を使って書かれているため、失敗時にエラーメッセージを表示するために必要なのはわずかな修正だけです：

```anchor evaluateExcept
def applyPrim : Arith → Int → Int → Except String Int
  | Arith.plus, x, y => pure (x + y)
  | Arith.minus, x, y => pure (x - y)
  | Arith.times, x, y => pure (x * y)
  | Arith.div, x, y =>
    if y == 0 then
      Except.error s!"Tried to divide {x} by zero"
    else pure (x / y)

def evaluateExcept : Expr Arith → Except String Int
  | Expr.const i => pure i
  | Expr.prim p e1 e2 =>
    evaluateExcept e1 >>= fun v1 =>
    evaluateExcept e2 >>= fun v2 =>
    applyPrim p v1 v2
```
変更点は、型シグネチャが {anchorName Names}`Option` ではなく {anchorTerm evaluateExcept}`Except String` に言及していることと、失敗した場合に {anchorName evaluateM}`none` ではなく {anchorName evaluateExcept}`Except.error` を使用していることだけです。評価器をモナドに対して多相にし、引数として {anchorName evaluateM}`applyPrim` を渡すことで、1つの評価器で両方の形式でのエラー報告ができるようになります：

```anchor evaluateM
def applyPrimOption : Arith → Int → Int → Option Int
  | Arith.plus, x, y => pure (x + y)
  | Arith.minus, x, y => pure (x - y)
  | Arith.times, x, y => pure (x * y)
  | Arith.div, x, y =>
    if y == 0 then
      none
    else pure (x / y)

def applyPrimExcept : Arith → Int → Int → Except String Int
  | Arith.plus, x, y => pure (x + y)
  | Arith.minus, x, y => pure (x - y)
  | Arith.times, x, y => pure (x * y)
  | Arith.div, x, y =>
    if y == 0 then
      Except.error s!"Tried to divide {x} by zero"
    else pure (x / y)

def evaluateM [Monad m]
    (applyPrim : Arith → Int → Int → m Int) :
    Expr Arith → m Int
  | Expr.const i => pure i
  | Expr.prim p e1 e2 =>
    evaluateM applyPrim e1 >>= fun v1 =>
    evaluateM applyPrim e2 >>= fun v2 =>
    applyPrim p v1 v2
```
:::

これを {anchorName evaluateMOption}`applyPrimOption` で使うとまさに最初の評価器と同じように動きます：
```anchor evaluateMOption
#eval evaluateM applyPrimOption fourteenDivided
```
```anchorInfo evaluateMOption
none
```
同様に、{anchorName evaluateMExcept}`applyPrimExcept` を用いるとエラーメッセージのバージョンと同じように動作します：
```anchor evaluateMExcept
#eval evaluateM applyPrimExcept fourteenDivided
```
```anchorInfo evaluateMExcept
Except.error "Tried to divide 14 by zero"
```

:::paragraph
このコードはさらに改善できます。関数 {anchorName evaluateMOption}`applyPrimOption` と {anchorName evaluateMExcept}`applyPrimExcept` の違いは除算の扱いだけであるため、除算を評価器の別のパラメータとして抽出することができます：

```anchor evaluateMRefactored
def applyDivOption (x : Int) (y : Int) : Option Int :=
    if y == 0 then
      none
    else pure (x / y)

def applyDivExcept (x : Int) (y : Int) : Except String Int :=
    if y == 0 then
      Except.error s!"Tried to divide {x} by zero"
    else pure (x / y)

def applyPrim [Monad m]
    (applyDiv : Int → Int → m Int) :
    Arith → Int → Int → m Int
  | Arith.plus, x, y => pure (x + y)
  | Arith.minus, x, y => pure (x - y)
  | Arith.times, x, y => pure (x * y)
  | Arith.div, x, y => applyDiv x y

def evaluateM [Monad m]
    (applyDiv : Int → Int → m Int) :
    Expr Arith → m Int
  | Expr.const i => pure i
  | Expr.prim p e1 e2 =>
    evaluateM applyDiv e1 >>= fun v1 =>
    evaluateM applyDiv e2 >>= fun v2 =>
    applyPrim applyDiv p v1 v2
```

このリファクタリングされたコードによって、2つのコードの実行の流れは失敗の扱いが異なるだけであるという事実がはっきりしました。
:::

# さらなる作用
%%%
tag := "monads-arithmetic-example-effects"
%%%

評価器を扱うにあたって興味深いことは、失敗と例外だけにとどまりません。除算の唯一の副作用は失敗ですが、ほかのプリミティブな演算子を式に追加することで、ほかの作用を表現することが可能になります。

追加のリファクタリングの最初のステップとして、プリミティブのデータ型から除算を抜き出します：

```anchor PrimCanFail
inductive Prim (special : Type) where
  | plus
  | minus
  | times
  | other : special → Prim special

inductive CanFail where
  | div
```
{anchorName PrimCanFail}`CanFail` という名前で、除算で導入される作用が潜在的な失敗であることを示唆します。

第二のステップは、{anchorName evaluateMMorePoly}`evaluateM` に対する除算のハンドラの引数の範囲を広げて、どんな特殊演算子でも処理できるようにすることです：

```anchor evaluateMMorePoly
def divOption : CanFail → Int → Int → Option Int
  | CanFail.div, x, y => if y == 0 then none else pure (x / y)

def divExcept : CanFail → Int → Int → Except String Int
  | CanFail.div, x, y =>
    if y == 0 then
      Except.error s!"Tried to divide {x} by zero"
    else pure (x / y)

def applyPrim [Monad m]
    (applySpecial : special → Int → Int → m Int) :
    Prim special → Int → Int → m Int
  | Prim.plus, x, y => pure (x + y)
  | Prim.minus, x, y => pure (x - y)
  | Prim.times, x, y => pure (x * y)
  | Prim.other op, x, y => applySpecial op x y

def evaluateM [Monad m]
    (applySpecial : special → Int → Int → m Int) :
    Expr (Prim special) → m Int
  | Expr.const i => pure i
  | Expr.prim p e1 e2 =>
    evaluateM applySpecial e1 >>= fun v1 =>
    evaluateM applySpecial e2 >>= fun v2 =>
    applyPrim applySpecial p v1 v2
```

## 作用なし
%%%
tag := "monads-arithmetic-example-no-effects"
%%%

{anchorName applyEmpty}`Empty` 型はコンストラクタを持たないため、Scala やKotlinの {Kotlin}`Nothing` 型のように値を持ちません。Scala とKotlinでは、{Kotlin}`Nothing` は決して結果を返さない計算を表現できます。たとえば、プログラムをクラッシュさせたり、例外を投げたり、常に無限ループに陥ったりする関数などです。関数やメソッドへの {Kotlin}`Nothing` 型の引数は、適切な引数値が存在しないため、デッドコードを表します。Lean は無限ループや例外をサポートしていないものの、{anchorName applyEmpty}`Empty` は型システムに対して、関数を呼び出すことができないことを示すものとして有用です。{anchorName nomatch}`E` がコンストラクタを持たない型の式であるとき、{anchorTerm nomatch}`nomatch E` という構文を使うと、現在の式が結果を返す必要がないことを Lean に示します。それは決して呼び出されることがないためです。

{anchorName PrimCanFail}`Prim` のパラメータとして {anchorName applyEmpty}`Empty` を使用することは、{anchorName evaluateMMorePoly}`Prim.plus`、{anchorName evaluateMMorePoly}`Prim.minus`、{anchorName evaluateMMorePoly}`Prim.times` 以外に追加のケースが無いことを意味します。{anchorName evaluateMMorePoly}`Prim.other` コンストラクタに入れる {anchorName nomatch}`Empty` 型の値を用意することは不可能だからです。2つの整数に {anchorName nomatch}`Empty` 型の演算子を適用する関数は決して呼び出すことができないため、この関数は結果を返す必要はありません。したがって、これは_任意の_モナドで使うことができます：

```anchor applyEmpty
def applyEmpty [Monad m] (op : Empty) (_ : Int) (_ : Int) : m Int :=
  nomatch op
```
恒等モナドである {anchorName evalId}`Id` と一緒に使うことで、何の作用も持たない式を評価することができます：
```anchor evalId
open Expr Prim in
#eval evaluateM (m := Id) applyEmpty (prim plus (const 5) (const (-14)))
```
```anchorInfo evalId
-9
```

## 非決定論探索
%%%
tag := "nondeterministic-search"
%%%

0による除算に遭遇した際に単純に失敗させる代わりに、その計算を諦めて別の入力を試すのも賢い選択でしょう。適切なモナドがあれば、同じ {anchorName evalId}`evaluateM` を使って失敗しない答えの_集合_を非決定論的に探索することができます。これには除算に加えて、結果の選択肢を指定する手段が必要になります。これを行う1つの方法は、失敗しない結果を探索している間に、評価者に引数のどちらかを選ぶように指示する関数 {lit}`choose` を式の言語に追加することです。

これで評価器の結果は単一の値ではなく値の多重集合になります。多重集合への評価のルールは以下の通りです：
 * 定数 $`n` は単集合 $`\{n\}` に評価されます。
 * 除算以外の算術演算子はオペランドのデカルト積から各ペアに対して呼び出されます。したがって $`X + Y` は $`\{ x + y \mid x ∈ X, y ∈ Y \}` に評価されます。
 * 除算 $`X / Y` は $`\{ x / y \mid x ∈ X, y ∈ Y, y ≠ 0\}` に評価されます。つまり、$`Y` に含まれるすべての $`0` の値は捨てられます。
 * 選択 $`\mathrm{choose}(x, y)` は $`\{ x, y \}` に評価されます。

例えば、 $`1 + \mathrm{choose}(2, 5)` は $`\{ 3, 6 \}` に、 $`1 + 2 / 0` は $`\{\}` に、 $`90 / (\mathrm{choose}(-5, 5) + 5)` は $`\{ 9 \}` にそれぞれ評価されます。集合ではなく多重集合を使うことで、要素の一意性チェックの必要性を除いてコードを単純化します。

:::paragraph
この非決定論的な作用を表現するモナドは答えが無い状況と、少なくとも1つの答えとそれ以外の答えがある状況を表現できなければなりません：

```anchor Many (module := Examples.Monads.Many)
inductive Many (α : Type) where
  | none : Many α
  | more : α → (Unit → Many α) → Many α
```
このデータ型は {anchorName fromList (module:=Examples.Monads.Many)}`List` にとってもそっくりです。異なる点として、リストでは {anchorName etc}`List.cons` で後続のリストを格納していたのに対して、{anchorName Many (module:=Examples.Monads.Many)}`more` は必要に応じて残りの値を計算する関数を格納しています。つまり、{anchorName Many (module:=Examples.Monads.Many)}`Many` の利用者は、ある程度の数の結果が見つかった時点で検索を停止することができます。
:::

:::paragraph
単一の結果はそれ以上の結果を返さない {anchorName Many (module:=Examples.Monads.Many)}`more` コンストラクタで表されます：

```anchor one (module := Examples.Monads.Many)
def Many.one (x : α) : Many α := Many.more x (fun () => Many.none)
```
:::

:::paragraph
計算結果の2つの多重集合の和は1つ目の多重集合が空かどうかをチェックすることによって計算できます。もし空であれば、2番目の多重集合が和の結果になります。そうでない場合、和は1つ目の多重集合の最初の要素に、1つ目の残りと2つ目の多重集合の和を続けたもので構成されます：

```anchor union (module := Examples.Monads.Many)
def Many.union : Many α → Many α → Many α
  | Many.none, ys => ys
  | Many.more x xs, ys => Many.more x (fun () => union (xs ()) ys)
```
:::

:::paragraph
探索プロセスをリストから始めると便利です。{anchorName fromList (module:=Examples.Monads.Many)}`Many.fromList` はリストを結果の多重集合に変換します：

```anchor fromList (module := Examples.Monads.Many)
def Many.fromList : List α → Many α
  | [] => Many.none
  | x :: xs => Many.more x (fun () => fromList xs)
```

同様に、検索の実行結果に対して、そこから何個かの値の抽出、もしくはすべて抽出できると便利です：

```anchor take (module := Examples.Monads.Many)
def Many.take : Nat → Many α → List α
  | 0, _ => []
  | _ + 1, Many.none => []
  | n + 1, Many.more x xs => x :: (xs ()).take n

def Many.takeAll : Many α → List α
  | Many.none => []
  | Many.more x xs => x :: (xs ()).takeAll
```
:::

{anchorTerm MonadMany (module:=Examples.Monads.Many)}`Monad Many` インスタンスは {anchorName MonadContract}`bind` 演算子を必要とします。非決定論的検索において、2つの演算の紐づけは、まず1つ目のステップからすべての可能性を取り出し、それらすべてについて後続のプログラムを走らせて、得られた結果の和を取ることで構成されます。言い換えると、例えば1つ目のステップで3つの可能性が返された場合、2つ目のステップではそれらすべてを試す必要があります。2つ目のステップでは各入力について任意の数の答えが返されるため、それらの和を取ることで探索空間全体を表現することになります。

```anchor bind (module := Examples.Monads.Many)
def Many.bind : Many α → (α → Many β) → Many β
  | Many.none, _ =>
    Many.none
  | Many.more x xs, f =>
    (f x).union (bind (xs ()) f)
```

{anchorName MonadMany (module:=Examples.Monads.Many)}`Many.one` と {anchorName MonadMany (module:=Examples.Monads.Many)}`Many.bind` はモナドの約定に従います。{anchorTerm bindLeft (module:=Examples.Monads.Many)}`Many.bind (Many.one v) f` が {anchorTerm bindLeft (module:=Examples.Monads.Many)}`f v` と同じであることをチェックするには、式として取りうるものを可能な限り評価することから始めます：
```anchorEvalSteps bindLeft (module := Examples.Monads.Many)
Many.bind (Many.one v) f
===>
Many.bind (Many.more v (fun () => Many.none)) f
===>
(f v).union (Many.bind Many.none f)
===>
(f v).union Many.none
```
空の多重集合は {anchorName union (module:=Examples.Monads.Many)}`union` に対して右単位であるので、答えは {anchorTerm bindLeft (module:=Examples.Monads.Many)}`f v` に等しくなります。{anchorTerm bindOne (module:=Examples.Monads.Many)}`Many.bind v Many.one` が {anchorName bindOne (module:=Examples.Monads.Many)}`v` と等しいことをチェックするには、{anchorName bindOne (module:=Examples.Monads.Many)}`Many.bind` が {anchorName bindOne (module:=Examples.Monads.Many)}`v` の各要素に {anchorName one (module:=Examples.Monads.Many)}`Many.one` を適用した和を取ることを考えてみましょう。言い換えると、もし {anchorName bindOne (module:=Examples.Monads.Many)}`v` が {anchorTerm vSet (module:=Examples.Monads.Many)}`{v₁, v₂, v₃, …, vₙ}` の形式である場合、{anchorTerm bindOne (module:=Examples.Monads.Many)}`Many.bind v Many.one` は {anchorTerm vSets (module:=Examples.Monads.Many)}`{v₁} ∪ {v₂} ∪ {v₃} ∪ … ∪ {vₙ}` であり、これは {anchorTerm vSet (module:=Examples.Monads.Many)}`{v₁, v₂, v₃, …, vₙ}` です。

最後に、{anchorName bind (module:=Examples.Monads.Many)}`Many.bind` の結合性のチェックは、{anchorTerm bindBindLeft (module:=Examples.Monads.Many)}`Many.bind (Many.bind v f) g` が {anchorTerm bindBindRight (module:=Examples.Monads.Many)}`Many.bind v (fun x => Many.bind (f x) g)` と同じであることを確かめましょう。もし {anchorName bindBindRight (module:=Examples.Monads.Many)}`v` が {anchorTerm vSet (module:=Examples.Monads.Many)}`{v₁, v₂, v₃, …, vₙ}` の形式である場合、まず以下のようになり：
```anchorEvalSteps bindUnion (module := Examples.Monads.Many)
Many.bind v f
===>
f v₁ ∪ f v₂ ∪ f v₃ ∪ … ∪ f vₙ
```
これから以下が導かれ、
```anchorEvalSteps bindBindLeft (module := Examples.Monads.Many)
Many.bind (Many.bind v f) g
===>
Many.bind (f v₁) g ∪
Many.bind (f v₂) g ∪
Many.bind (f v₃) g ∪
… ∪
Many.bind (f vₙ) g
```
また、同様に、
```anchorEvalSteps bindBindRight (module := Examples.Monads.Many)
Many.bind v (fun x => Many.bind (f x) g)
===>
(fun x => Many.bind (f x) g) v₁ ∪
(fun x => Many.bind (f x) g) v₂ ∪
(fun x => Many.bind (f x) g) v₃ ∪
… ∪
(fun x => Many.bind (f x) g) vₙ
===>
Many.bind (f v₁) g ∪
Many.bind (f v₂) g ∪
Many.bind (f v₃) g ∪
… ∪
Many.bind (f vₙ) g
```
したがって、両辺は等しくなるため、{anchorName bindAssoc (module:=Examples.Monads.Many)}`Many.bind` は結合的となります。

結果としてモナドのインスタンスは次のようになります：

```anchor MonadMany (module := Examples.Monads.Many)
instance : Monad Many where
  pure := Many.one
  bind := Many.bind
```
このモナドを使って、試しにリスト中の足し合わせたら15になるすべての組み合わせを計算してみます：

```anchor addsTo (module := Examples.Monads.Many)
def addsTo (goal : Nat) : List Nat → Many (List Nat)
  | [] =>
    if goal == 0 then
      pure []
    else
      Many.none
  | x :: xs =>
    if x > goal then
      addsTo goal xs
    else
      (addsTo goal xs).union
        (addsTo (goal - x) xs >>= fun answer =>
         pure (x :: answer))
```
探索プロセスはリストに対して再帰的に行われます。空のリストに対しては、ゴールが {anchorTerm addsTo (module:=Examples.Monads.Many)}`0` であれば探索を成功とし、そうでなければ失敗とします。リストが空でない場合、2つの可能性があります：リストの先頭がゴールより大きい場合とそうでない場合であり、前者の場合はどんな成功した探索にも寄与することができず、対して後者は可能性があります。もしリストの先頭が候補_ではない_場合、探索は後続のリストに対して実行されます。もし先頭要素が候補である場合、{anchorName union (module:=Examples.Monads.Many)}`Many.union` で組み合わされる2つの可能性があります：すなわち解が先頭要素を含む場合とそうでない場合です。先頭を含まない解は後続のリストに対して再帰することで得られ、先頭を含む解はゴールから先頭の値を引き、それと後続のリストに対する再帰呼び出し結果にもとの先頭要素を付け加えることで得られます。

ヘルパ {anchorName printList (module:=Examples.Monads.Many)}`printList` を使うと、1行に1つの結果が表示されるようになります：

```anchor printList (module := Examples.Monads.Many)
def printList [ToString α] : List α → IO Unit
  | [] => pure ()
  | x :: xs => do
    IO.println x
    printList xs
```
```anchor addsToFifteen (module := Examples.Monads.Many)
#eval printList (addsTo 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).takeAll
```
```anchorInfo addsToFifteen (module := Examples.Monads.Many)
[7, 8]
[6, 9]
[5, 10]
[4, 5, 6]
[3, 5, 7]
[3, 4, 8]
[2, 6, 7]
[2, 5, 8]
[2, 4, 9]
[2, 3, 10]
[2, 3, 4, 6]
[1, 6, 8]
[1, 5, 9]
[1, 4, 10]
[1, 3, 5, 6]
[1, 3, 4, 7]
[1, 2, 5, 7]
[1, 2, 4, 8]
[1, 2, 3, 9]
[1, 2, 3, 4, 5]
```

:::paragraph
結果の多重集合を生成する算術の評価器に戻ると、{anchorName NeedsSearch}`choose` 演算子を使って非決定論的に値を選択でき、0による除算はそれまでの選択を無効にします。

```anchor NeedsSearch
inductive NeedsSearch
  | div
  | choose

def applySearch : NeedsSearch → Int → Int → Many Int
  | NeedsSearch.choose, x, y =>
    Many.fromList [x, y]
  | NeedsSearch.div, x, y =>
    if y == 0 then
      Many.none
    else Many.one (x / y)
```
:::

:::paragraph
これらの演算子を用いて、先ほどの例を評価することができます：

```anchor opening
open Expr Prim NeedsSearch
```
```anchor searchA
#eval
  (evaluateM applySearch
    (prim plus (const 1)
      (prim (other choose) (const 2)
        (const 5)))).takeAll
```
```anchorInfo searchA
[3, 6]
```
```anchor searchB
#eval
  (evaluateM applySearch
    (prim plus (const 1)
      (prim (other div) (const 2)
        (const 0)))).takeAll
```
```anchorInfo searchB
[]
```
```anchor searchC
#eval
  (evaluateM applySearch
    (prim (other div) (const 90)
      (prim plus (prim (other choose) (const (-5)) (const 5))
        (const 5)))).takeAll
```
```anchorInfo searchC
[9]
```
:::

## カスタムの環境
%%%
tag := "custom-environments"
%%%

評価器は文字列を演算子として使えるようにし、文字列から演算子の実処理へのマッピングを提供することで、評価器をユーザが拡張できるようにすることができます。例えば、ユーザは剰余演算子や2つの引数に対して大きい方を返すものなどを評価器に拡張することができます。関数名から関数の実装へのマッピングは_環境_（environment）と呼ばれます。

環境は各再帰呼び出しで渡される必要があります。知らない人からすると、{anchorName evaluateM}`evaluateM` は環境を保持するために余分な引数を必要とし、この引数は呼び出しのたびに渡される必要があると思われるかもしれません。しかし、このように引数を渡すこともモナドの一種であるため、適切な {anchorName evaluateM}`Monad` インスタンスを使用することで、評価器を変更せずに使用することができます。

関数をモナドとして使用することは一般的に_リーダ_（reader）モナドと呼ばれます。リーダモナドで式を評価する場合、以下のルールが用いられます：
 * 定数 $`n` は定数関数 $`λ e . n` に評価され、
 * 算術演算子は引数をオペランドに渡す関数に評価され、したがって $`f + g` が $`λ e . f(e) + g(e)` に評価され、そして
 * カスタム演算子を評価すると、そのカスタム演算子を引数に適用した結果になります。そのため、$`f \ \mathrm{OP}\ g` を評価すると $$` λ e . \begin{cases} h(f(e), g(e)) & \mathrm{if}\ e\ \mathrm{contains}\ (\mathrm{OP}, h) \\ 0 & \mathrm{otherwise} \end{cases} ` になります。未知の演算子が適用された場合は、$`0` がフォールバックとして機能します。

:::paragraph
Leanでリーダモナドを定義するには、まず {anchorName Reader}`Reader` 型クラスとユーザが環境を把握するための作用を定義します：

```anchor Reader
def Reader (ρ : Type) (α : Type) : Type := ρ → α

def read : Reader ρ ρ := fun env => env
```
慣例として、環境はギリシャ文字 {anchorName Reader}`ρ` （発音は「rho」）が用いられます。
:::

:::paragraph
算術式の定数が定数関数に評価されるという事実から {anchorName Reader}`Reader` に対する {anchorName IdMonad}`pure` の適切な定義が定数関数であることが示唆されます：

```anchor ReaderPure
def Reader.pure (x : α) : Reader ρ α := fun _ => x
```
:::


他方、{anchorName MonadContract}`bind` は少々トリッキーです。この関数の型は {anchorTerm readerBindType}`Reader ρ α → (α → Reader ρ β) → Reader ρ β` になります。この型は {anchorName Reader}`Reader` の定義を展開した {anchorTerm readerBindTypeEval}`(ρ → α) → (α → ρ → β) → (ρ → β)` によって理解しやすくなります。これは第1引数として環境を受け入れる関数を受け取り、第2引数は環境を環境を受け入れる関数の結果を、さらに別の環境を受け入れる関数に変換しなければなりません。これらを組み合わせた結果自体が環境を待つような関数となります。

Leanを対話的に使うことで、この関数を書く手助けを得ることができます。最初のステップは、できるだけ多くのヒントを得るために、引数と戻り値の型をアンダースコア付きで明示的に書くことです：
```anchor readerbind0
def Reader.bind {ρ : Type} {α : Type} {β : Type}
  (result : ρ → α) (next : α → ρ → β) : ρ → β :=
  _
```
Lean はスコープ内でどの変数が使用可能か、そしてその結果に期待される型を記述したメッセージを提示します。記号 {lit}`⊢` は、地下鉄の入り口に似ていることから {deftech}_ターンスタイル_（turnstile）と呼ばれます。この記号はローカル変数と期待される型を分離しており、このメッセージでは期待される型は {anchorTerm readerbind0}`ρ → β` です：
```anchorError readerbind0
don't know how to synthesize placeholder
context:
ρ α β : Type
result : ρ → α
next : α → ρ → β
⊢ ρ → β
```

戻り値の型が関数であるため、最初のステップとしてアンダースコアの前に {kw}`fun` を付けるのが良いでしょう：
```anchor readerbind1
def Reader.bind {ρ : Type} {α : Type} {β : Type}
  (result : ρ → α) (next : α → ρ → β) : ρ → β :=
  fun env => _
```
この結果で得られるメッセージには、関数の引数がローカル変数として表示されるようになります：
```anchorError readerbind1
don't know how to synthesize placeholder
context:
ρ α β : Type
result : ρ → α
next : α → ρ → β
env : ρ
⊢ β
```

コンテキスト内で {anchorName readerbind2a}`β` を生成できるのは {anchorName readerbind2a}`next` のみですが、これを得るには引数が2つ必要です。それぞれの引数にもアンダースコアを設定してみます：
```anchor readerbind2a
def Reader.bind {ρ : Type} {α : Type} {β : Type}
  (result : ρ → α) (next : α → ρ → β) : ρ → β :=
  fun env => next _ _
```
2つのアンダースコアは以下に示している、それぞれに関連したメッセージを持ちます：
```anchorError readerbind2a
don't know how to synthesize placeholder
context:
ρ α β : Type
result : ρ → α
next : α → ρ → β
env : ρ
⊢ α
```
```anchorError readerbind2b
don't know how to synthesize placeholder
context:
ρ α β : Type
result : ρ → α
next : α → ρ → β
env : ρ
⊢ ρ
```

:::paragraph
1つ目のアンダースコアに取り掛かると、コンテキストで {anchorName readerbind3}`α` を生み出すことができるのはただ1つだけ、すなわち {anchorName readerbind3}`result` だけです：
```anchor readerbind3
def Reader.bind {ρ : Type} {α : Type} {β : Type}
  (result : ρ → α) (next : α → ρ → β) : ρ → β :=
  fun env => next (result _) _
```
ここで両方のアンダースコアは同じエラーメッセージになります：
```anchorError readerbind3
don't know how to synthesize placeholder
context:
ρ α β : Type
result : ρ → α
next : α → ρ → β
env : ρ
⊢ ρ
```
:::

:::paragraph
嬉しいことに、どちらのアンダースコアも {anchorName readerbind4}`env` で置き換えることができ、以下を得ます：

```anchor readerbind4
def Reader.bind {ρ : Type} {α : Type} {β : Type}
  (result : ρ → α) (next : α → ρ → β) : ρ → β :=
  fun env => next (result env) env
```
:::

最終的なバージョンは {anchorName Readerbind}`Reader` の展開を元に戻し、明示的な詳細を掃除することで得られます：

```anchor Readerbind
def Reader.bind
    (result : Reader ρ α)
    (next : α → Reader ρ β) : Reader ρ β :=
  fun env => next (result env) env
```

このような「型に従う」だけで正しい関数が書けるとは限らず、出来上がったプログラムを理解できないリスクもあります。しかし、書いていないプログラムよりも出来上がったプログラムの方が理解しやすいこともあり得ますし、アンダースコアを埋めていく過程で気づきを得ることもあります。今回の場合、{anchorName Readerbind}`Reader.bind` は {anchorName IdMonad}`Id` に対する {anchorName IdMonad}`bind` と同じように動作しますが、追加の引数を受け取り、それを引数に渡すという点が異なり、この直観はこれがどう動くかということへの理解を助けます。

定数関数を生成する {anchorName ReaderPure}`Reader.pure` と {anchorName Readerbind}`Reader.bind` はモナドの約定に従います。{anchorTerm ReaderMonad1}`Reader.bind (Reader.pure v) f` が {anchorTerm ReaderMonad1}`f v` に等しいことを確認するには、最後のステップまで定義を置き換えれば十分です：
```anchorEvalSteps ReaderMonad1
Reader.bind (Reader.pure v) f
===>
fun env => f ((Reader.pure v) env) env
===>
fun env => f ((fun _ => v) env) env
===>
fun env => f v env
===>
f v
```
すべての関数 {anchorName eta}`f` について、{anchorTerm eta}`fun x => f x` は {anchorName eta}`f` と同じであるため、約定の最初の部分が満たされます。{anchorTerm ReaderMonad2}`Reader.bind r Reader.pure` が {anchorName ReaderMonad2}`r` と同じであることを確認する場合にも同じテクニックが有効です：
```anchorEvalSteps ReaderMonad2
Reader.bind r Reader.pure
===>
fun env => Reader.pure (r env) env
===>
fun env => (fun _ => (r env)) env
===>
fun env => r env
```
リーダのアクション {anchorName ReaderMonad2}`r` はそれ自体が関数であるため、これは {anchorName ReaderMonad2}`r` と等しくなります。結合性をチェックするには、{anchorEvalStep ReaderMonad3a 0}`Reader.bind (Reader.bind r f) g` と {anchorEvalStep ReaderMonad3b 0}`Reader.bind r (fun x => Reader.bind (f x) g)` の両方について同じことを行います：
```anchorEvalSteps ReaderMonad3a
Reader.bind (Reader.bind r f) g
===>
fun env => g ((Reader.bind r f) env) env
===>
fun env => g ((fun env' => f (r env') env') env) env
===>
fun env => g (f (r env) env) env
```

{anchorEvalStep ReaderMonad3b 0}`Reader.bind r (fun x => Reader.bind (f x) g)` は同じ式に簡約されます：
```anchorEvalSteps ReaderMonad3b
Reader.bind r (fun x => Reader.bind (f x) g)
===>
Reader.bind r (fun x => fun env => g (f x env) env)
===>
fun env => (fun x => fun env' => g (f x env') env') (r env) env
===>
fun env => (fun env' => g (f (r env) env') env') env
===>
fun env => g (f (r env) env) env
```

以上より、{anchorTerm MonadReaderInst}`Monad (Reader ρ)` インスタンスが成立します：

```anchor MonadReaderInst
instance : Monad (Reader ρ) where
  pure x := fun _ => x
  bind x f := fun env => f (x env) env
```

式評価器に渡されるカスタム環境はペアのリストとして表すことができます：

```anchor Env
abbrev Env : Type := List (String × (Int → Int → Int))
```
例えば、{anchorName exampleEnv}`exampleEnv` は最大値と剰余関数を保持します：

```anchor exampleEnv
def exampleEnv : Env := [("max", max), ("mod", (· % ·))]
```

Leanには、ペアのリストのキーに関連付けられた値を見つける関数 {anchorName etc}`List.lookup` がすでに存在するため、{anchorName applyPrimReader}`applyPrimReader` はカスタム関数が環境に存在するかどうかをチェックするだけでよくなります。関数が不明な場合は {anchorTerm applyPrimReader}`0` を返します：

```anchor applyPrimReader
def applyPrimReader (op : String) (x : Int) (y : Int) : Reader Env Int :=
  read >>= fun env =>
  match env.lookup op with
  | none => pure 0
  | some f => pure (f x y)
```

{anchorName readerEval}`applyPrimReader` と式と一緒に {anchorName readerEval}`evaluateM` を使うと、環境が必要な関数になります。幸運なことに、{anchorName readerEval}`exampleEnv` が利用できます：
```anchor readerEval
open Expr Prim in
#eval
  evaluateM applyPrimReader
    (prim (other "max") (prim plus (const 5) (const 4))
      (prim times (const 3)
        (const 2)))
    exampleEnv
```
```anchorInfo readerEval
9
```

{anchorName Many (module:=Examples.Monads.Many)}`Many` と同様に、{anchorName Reader}`Reader` はほとんどの言語でエンコードすることが難しい作用の例ですが、型クラスとモナドによって他の作用と同じような利便性が提供されます。Common LispやClojure、Emacs Lispにある動的変数や特殊変数は {anchorName Reader}`Reader` のように使うことができます。同様に、SchemeやRacketのパラメータオブジェクトは {anchorName Reader}`Reader` に対応する作用です。Kotlinのイディオムであるコンテキストオブジェクトは似たような問題を解決することができますが、基本的には関数の引数を自動的に渡すための手段であるため、このイディオムは言語内の作用というよりはリーダモナドとしてエンコードされたものです。

## 演習問題
%%%
tag := "monads-arithmetic-example-exercises"
%%%

### 約定のチェック
%%%
tag := none
%%%

{anchorTerm StateMonad}`State σ` と {anchorTerm MonadOptionExcept}`Except ε` のモナドの約定をチェックしてください。


### 失敗付きのリーダ
%%%
tag := none
%%%
リーダモナドの例を修正して、カスタム演算子が定義されていない場合に単に0を返すのではなく、失敗を示すことができるようにしてください。つまり、以下の定義に対して：

```anchor ReaderFail
def ReaderOption (ρ : Type) (α : Type) : Type := ρ → Option α

def ReaderExcept (ε : Type) (ρ : Type) (α : Type) : Type := ρ → Except ε α
```
以下を行ってください：
 1. 適切な {lit}`pure` と {lit}`bind` の関数を書いてください
 2. これらの関数が {anchorName evaluateM}`Monad` の契約を満たすことを確認してください
 3. {anchorName ReaderFail}`ReaderOption` と {anchorName ReaderFail}`ReaderExcept` の {anchorName evaluateM}`Monad` インスタンスを書いてください。
 4. 適切な {anchorName evaluateM}`applyPrim` 演算子を定義し、いくつかの式に対して {anchorName evaluateM}`evaluateM` を使ってテストしてください。

### 評価器の追跡
%%%
tag := "monads-arithmetic-example-exercise-trace"
%%%

{anchorName MonadWriter}`WithLog` 型を評価器と一緒に用いることで、いくつかの演算の追跡をオプションで追加することができます。特に、{anchorName ToTrace}`ToTrace` 型は与えられた演算子を追跡するためのシグナルを提供します：

```anchor ToTrace
inductive ToTrace (α : Type) : Type where
  | trace : α → ToTrace α
```
追跡付きの評価器では、式は {anchorTerm ToTraceExpr}`Expr (Prim (ToTrace (Prim Empty)))` 型でなければなりません。これは、式の演算子が加算と減算、乗算で構成され、それぞれを追跡したもので補強していることを示します。一番内側の {anchorName ToTraceExpr}`Empty` によって、{anchorName ToTrace}`trace` の内部には特別な演算子は無く、基本的な3つの演算子だけであることを示しています。

以下を行ってください：
 1. {anchorTerm MonadWriter}`Monad (WithLog logged)` インスタンスを実装してください。
 2. 追跡される演算子をその引数に適用し、演算子とその引数をログ出力するための {anchorName applyTracedType}`applyTraced` 関数を書いてください。型は {anchorTerm applyTracedType}`ToTrace (Prim Empty) → Int → Int → WithLog (Prim Empty × Int × Int) Int` です。

もし演習問題を正しく解けたのなら、
```anchor evalTraced
open Expr Prim ToTrace in
#eval
  evaluateM applyTraced
    (prim (other (trace times))
      (prim (other (trace plus)) (const 1)
        (const 2))
      (prim (other (trace minus)) (const 3)
        (const 4)))
```
は以下の結果になるはずです。
```anchorInfo evalTraced
{ log := [(Prim.plus, 1, 2), (Prim.minus, 3, 4), (Prim.times, 3, -1)], val := -3 }
```

 ヒント：{anchorTerm ToTraceExpr}`Prim Empty` 型の値は結果のログに表示されます。それらを {kw}`#eval` の結果として表示するには、以下のインスタンスが必要です：

```anchor ReprInstances
deriving instance Repr for WithLog
deriving instance Repr for Empty
deriving instance Repr for Prim
```
