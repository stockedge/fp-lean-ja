module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.MonadTransformers.Conveniences"

#doc (Manual) "その他の便利な機能" =>
%%%
tag := "monad-transformer-conveniences"
file := "Additional-Conveniences"
%%%

# パイプ演算子
%%%
tag := "pipe-operators"
%%%

関数は通常、引数の前に書かれます。これはプログラムを左から右に読む際に、関数の_出力_が最重要だという見方を助長します。つまり、関数は達成すべきゴール（つまり計算すべき値）を持っており、そのプロセスをサポートするために引数を受け取るという視点です。しかし、プログラムの中には出力の生成のために入力が逐次的に改良されていく、という観点のほうが理解しやすいものも存在します。このような状況に対して、LeanはF#にあるものと似た_パイプライン_演算子を提供しています。パイプライン演算子はClojureのスレッディングマクロと同じ状況化で有用です。

パイプライン {anchorTerm pipelineShort}`E₁ |> E₂` は {anchorTerm pipelineShort}`E₂ E₁` の省略形です。例えば、以下を評価すると：
```anchor some5
#eval some 5 |> toString
```
以下の結果になります：
```anchorInfo some5
"(some 5)"
```
このように強調箇所を変えることでより読みやすくなるプログラムもありますが、多くのコンポーネントを含む場合にパイプラインはその本領を発揮します。

以下の定義に対して：

```anchor times3
def times3 (n : Nat) : Nat := n * 3
```
以下のパイプラインは：
```anchor itIsFive
#eval 5 |> times3 |> toString |> ("It is " ++ ·)
```
以下を出力します：
```anchorInfo itIsFive
"It is 15"
```
より一般的には、パイプラインの列 {anchorTerm pipeline}`E₁ |> E₂ |> E₃ |> E₄` は関数適用のネスト {anchorTerm pipeline}`E₄ (E₃ (E₂ E₁))` の省略形です。

パイプラインは反対向きに書くこともできます。この場合、変換する対象のデータを先に持ってきません；しかし、入れ子になった括弧が多くて読者が困るような場合にはパイプラインによって適用のステップを明確にすることができます。先ほどの例は以下の記述と等価です：
```anchor itIsAlsoFive
#eval ("It is " ++ ·) <| toString <| times3 <| 5
```
これは以下の短縮形です：
```anchor itIsAlsoFiveParens
#eval ("It is " ++ ·) (toString (times3 5))
```

Lean のメソッドのドット記法は、ドットの前の型名を使ってドットの後ろの演算子の名前空間を解決するもので、パイプラインと似た目的を提供しています。仮にパイプライン演算子が無くとも、{anchorTerm listReverse}`[1, 2, 3].reverse` の代わりに {anchorTerm listReverse}`List.reverse [1, 2, 3]` と書くことは可能です。しかし、パイプライン演算子はドットを付けた関数をたくさん使う場合でも便利です。{anchorTerm listReverseDropReverse}`([1, 2, 3].reverse.drop 1).reverse` は {anchorTerm listReverseDropReverse}`[1, 2, 3] |> List.reverse |> List.drop 1 |> List.reverse` と書くこともできます。この書き方では、ただ引数を受け取るという理由だけで式を括弧で囲む必要がなく、KotlinやC#のような言語での便利なメソッドチェーンを再現しています。ただし、この場合は名前空間を手動で指定する必要があります。そこで究極的な便利機能として、Lean は「パイプラインドット」演算子を提供しています。これは関数をパイプラインのようにグループ化しますが、名前空間を解決するために型名を使用します。「パイプラインドット」を使用すると、上記の例は {anchorTerm listReverseDropReversePipe}`[1, 2, 3] |>.reverse |>.drop 1 |>.reverse` と書き換えることができます。

# 無限ループ
%%%
tag := "infinite-loops"
%%%

{kw}`do` ブロックの中で、{kw}`repeat` キーワードを使うと無限ループを作れます。例えば、{anchorTerm spam}`"Spam!"` という文字列を連投するプログラムで以下のように使われます：

```anchor spam
def spam : IO Unit := do
  repeat IO.println "Spam!"
```
{kw}`repeat` ループは {kw}`for` ループと同じように {kw}`break` と {kw}`continue` をサポートしています。

{ref "streams"}[{lit}`feline` の実装] における {anchorName dump (module := FelineLib)}`dump` 関数は再帰関数を使って永遠に実行していました：
```anchor dump (module := FelineLib)
partial def dump (stream : IO.FS.Stream) : IO Unit := do
  let buf ← stream.read bufsize
  if buf.isEmpty then
    pure ()
  else
    let stdout ← IO.getStdout
    stdout.write buf
    dump stream
```
この関数は {kw}`repeat` を使うことで劇的に短縮できます：

```anchor dump
def dump (stream : IO.FS.Stream) : IO Unit := do
  let stdout ← IO.getStdout
  repeat do
    let buf ← stream.read bufsize
    if buf.isEmpty then break
    stdout.write buf
```

{anchorName spam}`spam` も {anchorName dump}`dump` も、それ自体が無限再帰ではないため {kw}`partial` として宣言する必要はありません。その代わりに、{kw}`repeat` は {anchorTerm names}`ForM` インスタンスが {kw}`partial` である型を使用します。関数の部分性は、関数の呼び出し時に「感染」することはありません。

# whileループ
%%%
tag := "while-loops"
%%%

局所的な可変性を使ってプログラムを書く場合、{kw}`while` ループは {kw}`if` で {kw}`break` をガードするような {kw}`repeat` よりも便利です：

```anchor dumpWhile
def dump (stream : IO.FS.Stream) : IO Unit := do
  let stdout ← IO.getStdout
  let mut buf ← stream.read bufsize
  while not buf.isEmpty do
    stdout.write buf
    buf ← stream.read bufsize
```
裏では、{kw}`while` は {kw}`repeat` をよりシンプルにした表記にすぎません。
