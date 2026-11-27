module
public import VersoManual
import FPLean.Examples


open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "FelineLib"


#doc (Manual) "その他の便利機能" =>
%%%
tag := "hello-world-conveniences"
file := "Additional-Conveniences"
%%%

# ネストされたアクション
%%%
tag := "nested-actions"
%%%

:::paragraph
{lit}`feline` の関数の多くは {anchorName dump}`IO` アクションの結果に名前を付けてすぐ一度だけ使うというパターンを繰り返していました。例えば、{moduleName}`dump` の場合：
```anchor dump
partial def dump (stream : IO.FS.Stream) : IO Unit := do
  let buf ← stream.read bufsize
  if buf.isEmpty then
    pure ()
  else
    let stdout ← IO.getStdout
    stdout.write buf
    dump stream
```

{moduleName (anchor:=stdoutBind)}`stdout` のところでこのパターンが発生しています：
```anchor stdoutBind
    let stdout ← IO.getStdout
    stdout.write buf
```

同様に、{moduleName}`fileStream` も以下のコード片を含みます：
```anchor fileExistsBind
  let fileExists ← filename.pathExists
  if not fileExists then
```
:::

:::paragraph
Leanが {moduleTerm}`do` ブロックをコンパイルする時、括弧のすぐ下にある左矢印からなる式は、それを包含する最も近い {moduleTerm}`do` に持ち上げられ、その式の結果が一意な名前に束縛されます。この一意名でもともとの式が置き換えられます。つまり、{moduleName (module := Examples.Cat)}`dump` は次のように書くこともできます：

```anchor dump (module:=Examples.Cat)
partial def dump (stream : IO.FS.Stream) : IO Unit := do
  let buf ← stream.read bufsize
  if buf.isEmpty then
    pure ()
  else
    (← IO.getStdout).write buf
    dump stream
```

このバージョンの {anchorName dump (module := Examples.Cat)}`dump` では、一度しか使わない名前の導入を避けることができるため、プログラムを大幅に簡略にすることができます。ネストされた式のコンテキストからLeanが持ち上げた {moduleName (module := Examples.Cat)}`IO` アクションは_ネストされたアクション_と呼ばれます。
:::

:::paragraph
{moduleName (module := Examples.Cat)}`fileStream` も同じテクニックを使って簡略にできます：

```anchor fileStream (module := Examples.Cat)
def fileStream (filename : System.FilePath) : IO (Option IO.FS.Stream) := do
  if not (← filename.pathExists) then
    (← IO.getStderr).putStrLn s!"File not found: {filename}"
    pure none
  else
    let handle ← IO.FS.Handle.mk filename IO.FS.Mode.read
    pure (some (IO.FS.Stream.ofHandle handle))
```

ここでは、{anchorName fileStream (module := Examples.Cat)}`handle` というローカル名をネストされたアクションを使って削除することもできますが、その場合は式が長く複雑になってしまいます。ネストされたアクションを使うことが良い場合が多いとはいえ、中間的な結果に名前を付けておくと便利なこともあります。
:::

しかし、ネストされたアクションは {moduleTerm (module := Examples.Cat)}`do` ブロックの中で起こる {moduleName (module := Examples.Cat)}`IO` アクションの短縮表記に過ぎないことを覚えておくことが重要です。アクションの実行に伴う副作用は同じ順序で発生し、副作用の実行が式の評価と混在することはありません。したがって、入れ子になったアクションは {kw}`if` の分岐から持ち上げられません。

これが混乱を招く可能性がある例として、実行されたことを世界に通知した後にデータを返す以下の補助的な定義を考えてみましょう：

```anchor getNumA (module := Examples.Cat)
def getNumA : IO Nat := do
  (← IO.getStdout).putStrLn "A"
  pure 5
```

```anchor getNumB (module := Examples.Cat)
def getNumB : IO Nat := do
  (← IO.getStdout).putStrLn "B"
  pure 7
```

これらの定義はユーザ入力を検証したり、データベースを読み込んだり、ファイルを開いたりするようなより複雑な {anchorName getNumB (module:=Examples.Cat)}`IO` コードの代用を意図しています。

数字Aが5の時は {moduleTerm (module := Examples.Cat)}`0` を、それ以外の時は B の数値を表示するプログラムは次のように書けるかもしれません：

```anchor testEffects (module := Examples.Cat)
def test : IO Unit := do
  let a : Nat := if (← getNumA) == 5 then 0 else (← getNumB)
  (← IO.getStdout).putStrLn s!"The answer is {a}"
```

このプログラムは次と同等になります。

```anchor testEffectsExpanded (module := Examples.Cat)
def test : IO Unit := do
  let x ← getNumA
  let y ← getNumB
  let a : Nat := if x == 5 then 0 else y
  (← IO.getStdout).putStrLn s!"The answer is {a}"
```

これは {moduleName (module := Examples.Cat)}`getNumB` を実行します。このとき、{moduleName (module := Examples.Cat)}`getNumA` の結果が {moduleTerm (module := Examples.Cat)}`5` と等しいかどうかは関係ありません。このような混乱を防ぐため、{kw}`if` それ自体が {moduleTerm (module := Examples.Cat)}`do` 内の行でない場合、その中では入れ子になったアクションは許可されません。その結果、次のエラーメッセージが出力されます。

```anchorError testEffects (module := Examples.Cat)
Nested action `← getNumB` must be nested inside a `do` expression.
```


# {lit}`do` の柔軟なレイアウト
%%%
tag := "do-layout-syntax"
%%%

Leanにおいて、{moduleTerm (module := Examples.Cat)}`do` 式は空白に対して敏感です。{moduleTerm (module := Examples.Cat)}`do` の各 {moduleName (module := Examples.Cat)}`IO` アクションや局所的な束縛はそれぞれ独立した行で始まり、インデントも同じでなければなりません。ほとんどすべての {moduleTerm (module := Examples.Cat)}`do` はこのように書くべきです。しかしまれに空白やインデントを手動で制御する必要や、複数の小さなアクションを1行に書くと便利な場合があります。このような場合、改行はセミコロンに、インデントは波括弧に置き換えることができます。

例えば、以下のプログラムはすべての等価です：

```anchor helloOne (module := Examples.Cat)
-- This version uses only whitespace-sensitive layout
def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout

  stdout.putStrLn "How would you like to be addressed?"
  let name := (← stdin.getLine).trimAscii
  stdout.putStrLn s!"Hello, {name}!"
```

```anchor helloTwo (module := Examples.Cat)
-- This version is as explicit as possible
def main : IO Unit := do {
  let stdin ← IO.getStdin;
  let stdout ← IO.getStdout;

  stdout.putStrLn "How would you like to be addressed?";
  let name := (← stdin.getLine).trimAscii;
  stdout.putStrLn s!"Hello, {name}!"
}
```

```anchor helloThree (module := Examples.Cat)
-- This version uses a semicolon to put two actions on the same line
def main : IO Unit := do
  let stdin ← IO.getStdin; let stdout ← IO.getStdout

  stdout.putStrLn "How would you like to be addressed?"
  let name := (← stdin.getLine).trimAscii
  stdout.putStrLn s!"Hello, {name}!"
```


慣用的なLeanの {moduleTerm (module := Examples.Cat)}`do` のコードでは波括弧を使うことはほとんどありません。

# {kw}`#eval` による {lit}`IO` アクションの実行
%%%
tag := "eval-io"
%%%

Leanの {moduleTerm (module := Examples.Cat)}`#eval` コマンドは単に式の評価だけでなく、{moduleName (module := Examples.Cat)}`IO` アクションを実行するために使用することができます。通常、{moduleTerm (module := Examples.Cat)}`#eval` コマンドをLeanファイルに追加すると、Leanは指定された式を評価し、結果の値を文字列に変換して、その文字列をツールチップやinfoウィンドウに表示します。{moduleName (module := Examples.Cat)}`IO` アクションは文字列に変換できないからといって失敗させるのではなく、{moduleTerm (module := Examples.Cat)}`#eval` はそのアクションを実行し、その副作用を執り行います。実行結果が {moduleName (module := Examples.Cat)}`Unit` 型の値 {moduleTerm (module := Examples.Cat)}`()` の場合、結果の文字列は表示されませんが、文字列に変換できる型であればLeanは結果の値を表示します。

:::paragraph
つまり、{moduleName (module := Examples.HelloWorld)}`countdown` と {moduleName (module := Examples.HelloWorld)}`runActions` の定義があらかじめ与えられているとした時：

```anchor evalDoesIO (module := Examples.HelloWorld)
#eval runActions (countdown 3)
```

は以下を出力します。

```anchorInfo evalDoesIO (module := Examples.HelloWorld)
3
2
1
Blast off!
```
:::

これは {moduleName (module := Examples.HelloWorld)}`IO` アクションを実行することによって生成される出力であり、アクション自体の不透明な表現ではありません。言い換えれば、{moduleName (module := Examples.HelloWorld)}`IO` アクションに対して {moduleTerm (module := Examples.HelloWorld)}`#eval` は指定された式の_評価_と、結果のアクションの値の_実行_をどちらも行います。

{moduleName (module := Examples.HelloWorld)}`IO` アクションを {moduleTerm (module := Examples.HelloWorld)}`#eval` で手早くテストする方が、プログラム全体をコンパイルして実行するよりずっと便利な場合があります。ただし、いくつかの制限があります。たとえば、標準入力から読み取っても空の入力が返されるだけです。また、{moduleName (module := Examples.HelloWorld)}`IO` アクションは、Lean がユーザに提供する診断情報を更新する必要が生じるたびに再実行されます。この再実行は、予測できないタイミングで起こる可能性があります。たとえば、ファイルを読み書きするアクションは、予期せず読み書きを行ってしまうことがあります。
