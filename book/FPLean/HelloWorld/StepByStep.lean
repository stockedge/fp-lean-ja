module
public import VersoManual
import FPLean.Examples


open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "HelloName"

example_module Examples.HelloWorld



#doc (Manual) "ステップ・バイ・ステップ" =>
%%%
tag := "step-by-step"
file := "Step-By-Step"
%%%

:::paragraph
{moduleTerm}`do` ブロックは一行ずつ実行できます。前の節のプログラムから始めましょう：

```anchor block1
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  stdout.putStrLn "How would you like to be addressed?"
  let input ← stdin.getLine
  let name := input.dropEndWhile Char.isWhitespace
  stdout.putStrLn s!"Hello, {name}!"
```
:::

# 標準入出力
%%%
tag := "stdio"
%%%

:::paragraph
最初の行は {anchor line1}`let stdin ← IO.getStdin` で残りの部分は以下の通りです：
```anchor block2
  let stdout ← IO.getStdout
  stdout.putStrLn "How would you like to be addressed?"
  let input ← stdin.getLine
  let name := input.dropEndWhile Char.isWhitespace
  stdout.putStrLn s!"Hello, {name}!"
```
:::

{anchorTerm block2}`←` を使った {kw}`let` 文を実行するには、まず矢印の右側にある式（この場合は {moduleTerm}`IO.getStdin`）を評価します。この式は単なる変数なので、その値が参照されます。結果として得られる値は組み込みのプリミティブな {moduleTerm}`IO` アクションです。次のステップはこの {moduleTerm}`IO` アクションを実行し、標準入力ストリームを表す値を得ることです。この値は {moduleTerm}`IO.FS.Stream` 型です。標準入力はその後、矢印の左側の名前（ここでは {anchorTerm line1}`stdin`）に関連付けられ、{moduleTerm}`do` ブロックの残りの部分で使用されます。

2行目の {anchor line2}`let stdout ← IO.getStdout` の実行も同様に進みます。まず、{moduleTerm}`IO.getStdout` という式が評価され、標準出力を返す {moduleTerm}`IO` アクションが得られます。次に、このアクションが実行され、実際に標準出力が返されます。最後に、この値が {anchorTerm line2}`stdout` という名前に関連付けられ、{moduleTerm}`do` ブロックの残りの部分で使用されます。

# 質問をする
%%%
tag := "asking-a-question"
%%%

:::paragraph
{anchorTerm line1}`stdin` と {anchorTerm line2}`stdout` が定まったので、ブロックの残りの部分は質問と答えから構成されます：
```anchor block3
  stdout.putStrLn "How would you like to be addressed?"
  let input ← stdin.getLine
  let name := input.dropEndWhile Char.isWhitespace
  stdout.putStrLn s!"Hello, {name}!"
```
:::

ブロックの最初の文である {anchor line3}`stdout.putStrLn "How would you like to be addressed?"` は式から成り立っています。式を実行するにはまず評価します。今回の場合、{moduleTerm}`IO.FS.Stream.putStrLn` は {moduleTerm}`IO.FS.Stream → String → IO Unit` 型を持ちます。これはストリームと文字列を受け取り、{moduleTerm}`IO` アクションを返す関数であることを意味します。この式は関数呼び出しのために {ref "behind-the-scenes"}[アクセサ記法]を使用しています。呼び出された関数には標準出力ストリームと文字列の2つの引数が適用されます。よってこの式の値は文字列と改行文字を出力ストリームに書き込む {moduleTerm}`IO` アクションです。値が決まった後、次のステップでそれを実行することにより、実際に文字列と改行文字が {anchorTerm setup}`stdout` に書き込まれます。式だけで構成される文は新しい変数を導入しません。

次の文は {anchor line4}`let input ← stdin.getLine` です。{moduleTerm}`IO.FS.Stream.getLine` は {moduleTerm}`IO.FS.Stream → IO String` 型を持ちます。これはストリームを受け取り、文字列を返す {moduleTerm}`IO` アクションであることを意味します。これもアクセサ記法の一例です。この {moduleTerm}`IO` アクションが実行されると、プログラムはユーザが入力を完了するまで待機します。ユーザが「{lit}`David`」と入力したとすると、結果として得られる文字列（{lit}`"David\n"`）は {anchorTerm block5}`input` に関連付けられます（{lit}`\n` はエスケープシーケンスでここでは改行文字を表します）。

```anchor block5
  let name := input.dropEndWhile Char.isWhitespace
  stdout.putStrLn s!"Hello, {name}!"
```

:::paragraph
次の行 {anchor line5}`let name := input.dropEndWhile Char.isWhitespace` は {kw}`let` 文です。このプログラムの他の {kw}`let` 文とは異なり、{anchorTerm line4}`←` ではなく {anchorTerm block5}`:=` を使用しています。これは、式が評価されるものの、その結果の値は {moduleTerm}`IO` アクションである必要はなく、実行もされないことを意味します。今回の場合、{moduleName}`String.dropEndWhile` は文字列と {ref "string-matching"}[パターン] を受け取り、パターンに一致する部分文字列を末尾から全て削除した {tech}[文字列スライス] を返します。例えば、

```anchorTerm dropBang (module := Examples.HelloWorld)
#eval "Hello!!!".dropEndWhile (· == '!')
```

は次の文字列を返します。

```anchorInfo dropBang (module := Examples.HelloWorld)
Hello
```

また、

```anchorTerm dropNonLetter (module := Examples.HelloWorld)
#eval "Hello...   ".dropEndWhile (fun c => not (c.isAlphanum))
```

は次の文字列を返し、

```anchorInfo dropNonLetter (module := Examples.HelloWorld)
Hello
```

このように文字列の右側から英数字ではない文字を全て削除します。現在のプログラムの行では、空白文字（空白文字として改行文字も含まれる）が入力文字列の右側から削除され、その結果得られる {lit}`David` がこのブロックの残りの部分で {anchorTerm block5}`name` に関連付けられます。
:::

# ユーザへの挨拶
%%%
tag := "greeting"
%%%

:::paragraph
{moduleTerm}`do` ブロック内で実行される残りの文は以下の1行です：
```anchor line6
  stdout.putStrLn s!"Hello, {name}!"
```
:::

{anchorTerm line6}`putStrLn` への文字列引数は文字列補完によって構築され、{moduleTerm (module := Examples.HelloWorld)}`"Hello, David!"` という文字列になります。この文は式なので、評価されると、文字列を改行とともに標準出力に表示する {moduleTerm}`IO` アクションが得られます。この式が評価されると、結果として得られる {moduleTerm}`IO` アクションが実行され、挨拶が表示されます。

# 値としての {lit}`IO` アクション
%%%
tag := "actions-as-values"
%%%


上記の説明では、式の評価と {moduleTerm}`IO` アクションの実行の区別がなぜ必要なのかわかりにくいかもしれません。結局のところ、各アクションは生成された直後に実行されます。他の言語のように、評価中に作用を実行しないのはなぜでしょうか？

答えは2つあります。まず、評価と実行を分離することで、プログラムはどの関数が副作用を持つか明示的に示す必要があります。副作用を持たないプログラムの部分は数学的な推論がしやすいため、プログラマが頭の中で考える場合でも Lean の形式証明の機能を使う場合でも、この分離はバグを回避しやすくします。次に、すべての {moduleTerm}`IO` アクションが生成された時点で実行される必要はありません。アクションを実行せずに記述できる機能により、通常の関数を制御構造として使用できるようになります。

:::paragraph
例えば、{anchorName twice (module:=Examples.HelloWorld)}`twice` 関数は {moduleTerm}`IO` アクションを引数にとり、引数のアクションを2回実行する新しいアクションを返します。

```anchor twice (module := Examples.HelloWorld)
def twice (action : IO Unit) : IO Unit := do
  action
  action
```

実行

```anchorTerm twiceShy (module := Examples.HelloWorld)
twice (IO.println "shy")
```

結果は、

```anchorInfo twiceShy (module := Examples.HelloWorld)
shy
shy
```

のように出力されます。これは、基礎となるアクションを任意の回数実行するバージョンに一般化できます：

```anchor nTimes (module := Examples.HelloWorld)
def nTimes (action : IO Unit) : Nat → IO Unit
  | 0 => pure ()
  | n + 1 => do
    action
    nTimes action n
```
:::

:::paragraph
基底ケースである {moduleTerm (module := Examples.HelloWorld)}`Nat.zero` では、結果は {moduleTerm (module := Examples.HelloWorld)}`pure ()` です。{moduleTerm (module := Examples.HelloWorld)}`pure` 関数は副作用のない {moduleTerm (module := Examples.HelloWorld)}`IO` アクションを作成し、{moduleTerm (module := Examples.HelloWorld)}`pure` の引数（この場合 {moduleTerm (module := Examples.HelloWorld)}`Unit` のコンストラクタ）を返します。何もせず何の興味深いものも返さないアクションである {moduleTerm (module := Examples.HelloWorld)}`pure ()` はとても退屈であると同時に非常に便利です。再帰的なステップでは、{moduleTerm (module := Examples.HelloWorld)}`do` ブロックを使って、最初に {moduleTerm (module := Examples.HelloWorld)}`action` を実行した後にその再帰呼び出しの結果を実行するアクションを作成します。{anchor nTimes3 (module := Examples.HelloWorld)}`#eval nTimes (IO.println "Hello") 3` を実行すると次の出力が得られます：

```anchorInfo nTimes3 (module := Examples.HelloWorld)
Hello
Hello
Hello
```

:::

:::paragraph
制御構造として関数を使うことに加えて、{moduleTerm (module := Examples.HelloWorld)}`IO` アクションが第一級の値であるということは、後で実行するためにその値をデータ構造として保存できることを意味します。例えば、{moduleName (module := Examples.HelloWorld)}`countdown` 関数は {moduleTerm (module := Examples.HelloWorld)}`Nat` を引数にとり、未実行の {moduleTerm (module := Examples.HelloWorld)}`Nat` ごとの {moduleTerm (module := Examples.HelloWorld)}`IO` アクションのリストを返します：

```anchor countdown (module := Examples.HelloWorld)
def countdown : Nat → List (IO Unit)
  | 0 => [IO.println "Blast off!"]
  | n + 1 => IO.println s!"{n + 1}" :: countdown n
```

この関数は副作用がなく、何も出力しません。例えば、引数にこの関数を適用して、結果として得られるアクションのリストの長さを確認することができます：

```anchor from5  (module := Examples.HelloWorld)
def from5 : List (IO Unit) := countdown 5
```

このリストは6つの要素を含みます（各数値ごとのアクションに加えて、ゼロのときの {moduleTerm (module := Examples.HelloWorld)}`"Blast off!"`）：

```anchorTerm from5length (module := Examples.HelloWorld)
#eval from5.length
```

```anchorInfo from5length (module := Examples.HelloWorld)
6
```

:::

:::paragraph
{moduleTerm (module := Examples.HelloWorld)}`runActions` 関数はアクションのリストを受け取り、それらを順番に実行する一つのアクションを構築します：

```anchor runActions (module := Examples.HelloWorld)
def runActions : List (IO Unit) → IO Unit
  | [] => pure ()
  | act :: actions => do
    act
    runActions actions
```

これは {moduleName (module := Examples.HelloWorld)}`nTimes` と同じ構造ですが、{moduleName (module := Examples.HelloWorld)}`Nat.succ` ごとに実行されるアクションが1つずつあるのではなく、{moduleName (module := Examples.HelloWorld)}`List.cons` ごとに実行されるアクションがあります。同様に、{moduleName (module := Examples.HelloWorld)}`runActions` はそれ自体ではアクションを実行しません。アクションを実行する新しいアクションを作成し、そのアクションは {moduleName (module := Examples.HelloWorld)}`main` の一部として実行される位置に置かなければいけません：

```anchor main (module := Examples.HelloWorld)
def main : IO Unit := runActions from5
```

このプログラムを実行すると、以下のような出力が得られます：

```commands countdownFromFive ""
$ countdown
5
4
3
2
1
Blast off!
```

:::

:::paragraph
プログラムを実行したときに何が起こっているのでしょうか？最初のステップは {moduleName (module := Examples.HelloWorld)}`main` の評価です。以下のように実行されます：

```anchorEvalSteps evalMain  (module := Examples.HelloWorld)
main
===>
runActions from5
===>
runActions (countdown 5)
===>
runActions
  [IO.println "5",
   IO.println "4",
   IO.println "3",
   IO.println "2",
   IO.println "1",
   IO.println "Blast off!"]
===>
do IO.println "5"
   IO.println "4"
   IO.println "3"
   IO.println "2"
   IO.println "1"
   IO.println "Blast off!"
   pure ()
```

{moduleTerm (module := Examples.HelloWorld)}`IO` アクションの結果は {moduleTerm (module := Examples.HelloWorld)}`do` ブロックです。{moduleTerm (module := Examples.HelloWorld)}`do` ブロックの各ステップが1つずつ実行され、期待する出力が得られます。最後のステップである {moduleTerm (module := Examples.HelloWorld)}`pure ()` は何の作用もなく、{moduleTerm (module := Examples.HelloWorld)}`runActions` の定義として基底ケースが必要なため存在しています。
:::

# 演習問題
%%%
tag := "step-by-step-exercise"
%%%

:::paragraph
次のプログラムの実行を、紙の上でステップ実行してください：

```anchor ExMain (module := Examples.HelloWorld)
def main : IO Unit := do
  let englishGreeting := IO.println "Hello!"
  IO.println "Bonjour!"
  englishGreeting
```

プログラムをステップ実行しながら、いつ式が評価されて、いつ {moduleTerm (module := Examples.HelloWorld)}`IO` アクションが実行されるかを確認してください。{moduleTerm (module := Examples.HelloWorld)}`IO` アクションを実行した結果、副作用が発生したときは、それを書き留めます。紙の上での実行が終わった後、Lean を使ってプログラムを実行し、副作用に関するあなたの予想が正しかったかを再確認してください。
:::
