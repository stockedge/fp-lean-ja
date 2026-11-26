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
The first line is {anchor line1}`let stdin ← IO.getStdin`, while the remainder is:
```anchor block2
  let stdout ← IO.getStdout
  stdout.putStrLn "How would you like to be addressed?"
  let input ← stdin.getLine
  let name := input.dropEndWhile Char.isWhitespace
  stdout.putStrLn s!"Hello, {name}!"
```
:::

To execute a {kw}`let` statement that uses a {anchorTerm block2}`←`, start by evaluating the expression to the right of the arrow (in this case, {moduleTerm}`IO.getStdin`).
Because this expression is just a variable, its value is looked up.
The resulting value is a built-in primitive {moduleTerm}`IO` action.
The next step is to execute this {moduleTerm}`IO` action, resulting in a value that represents the standard input stream, which has type {moduleTerm}`IO.FS.Stream`.
Standard input is then associated with the name to the left of the arrow (here {anchorTerm line1}`stdin`) for the remainder of the {moduleTerm}`do` block.

Executing the second line, {anchor line2}`let stdout ← IO.getStdout`, proceeds similarly.
First, the expression {moduleTerm}`IO.getStdout` is evaluated, yielding an {moduleTerm}`IO` action that will return the standard output.
Next, this action is executed, actually returning the standard output.
Finally, this value is associated with the name {anchorTerm line2}`stdout` for the remainder of the {moduleTerm}`do` block.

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

The first statement in the block, {anchor line3}`stdout.putStrLn "How would you like to be addressed?"`, consists of an expression.
To execute an expression, it is first evaluated.
In this case, {moduleTerm}`IO.FS.Stream.putStrLn` has type {moduleTerm}`IO.FS.Stream → String → IO Unit`.
This means that it is a function that accepts a stream and a string, returning an {moduleTerm}`IO` action.
The expression uses {ref "behind-the-scenes"}[accessor notation] for a function call.
This function is applied to two arguments: the standard output stream and a string.
The value of the expression is an {moduleTerm}`IO` action that will write the string and a newline character to the output stream.
Having found this value, the next step is to execute it, which causes the string and newline to actually be written to {anchorTerm setup}`stdout`.
Statements that consist only of expressions do not introduce any new variables.

The next statement in the block is {anchor line4}`let input ← stdin.getLine`.
{moduleTerm}`IO.FS.Stream.getLine` has type {moduleTerm}`IO.FS.Stream → IO String`, which means that it is a function from a stream to an {moduleTerm}`IO` action that will return a string.
Once again, this is an example of accessor notation.
This {moduleTerm}`IO` action is executed, and the program waits until the user has typed a complete line of input.
Assume the user writes “{lit}`David`”.
The resulting line ({lit}`"David\n"`) is associated with {anchorTerm block5}`input`, where the escape sequence {lit}`\n` denotes the newline character.

```anchor block5
  let name := input.dropEndWhile Char.isWhitespace
  stdout.putStrLn s!"Hello, {name}!"
```

:::paragraph
The next line, {anchor line5}`let name := input.dropEndWhile Char.isWhitespace`, is a {kw}`let` statement.
Unlike the other {kw}`let` statements in this program, it uses {anchorTerm block5}`:=` instead of {anchorTerm line4}`←`.
This means that the expression will be evaluated, but the resulting value need not be an {moduleTerm}`IO` action and will not be executed.
In this case, {moduleName}`String.dropEndWhile` takes a string and a {ref "string-matching"}[pattern] and returns a {tech}[string slice] from which all substrings at the end of the string that match the pattern have been removed.
For example,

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

in which all non-alphanumeric characters have been removed from the right side of the string.
In the current line of the program, whitespace characters (including the newline) are removed from the right side of the input string, resulting in {lit}`David`, which is associated with {anchorTerm block5}`name` for the remainder of the block.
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
For example, the function {anchorName twice (module:=Examples.HelloWorld)}`twice` takes an {moduleTerm}`IO` action as its argument, returning a new action that will execute the argument action twice.

```anchor twice (module := Examples.HelloWorld)
def twice (action : IO Unit) : IO Unit := do
  action
  action
```

Executing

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
In the base case for {moduleTerm (module := Examples.HelloWorld)}`Nat.zero`, the result is {moduleTerm (module := Examples.HelloWorld)}`pure ()`.
The function {moduleTerm (module := Examples.HelloWorld)}`pure` creates an {moduleTerm (module := Examples.HelloWorld)}`IO` action that has no side effects, but returns {moduleTerm (module := Examples.HelloWorld)}`pure`'s argument, which in this case is the constructor for {moduleTerm (module := Examples.HelloWorld)}`Unit`.
As an action that does nothing and returns nothing interesting, {moduleTerm (module := Examples.HelloWorld)}`pure ()` is at the same time utterly boring and very useful.
In the recursive step, a {moduleTerm (module := Examples.HelloWorld)}`do` block is used to create an action that first executes {moduleTerm (module := Examples.HelloWorld)}`action` and then executes the result of the recursive call.
Executing {anchor nTimes3 (module := Examples.HelloWorld)}`#eval nTimes (IO.println "Hello") 3` causes the following output:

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

The resulting {moduleTerm (module := Examples.HelloWorld)}`IO` action is a {moduleTerm (module := Examples.HelloWorld)}`do` block.
Each step of the {moduleTerm (module := Examples.HelloWorld)}`do` block is then executed, one at a time, yielding the expected output.
The final step, {moduleTerm (module := Examples.HelloWorld)}`pure ()`, does not have any effects, and it is only present because the definition of {moduleTerm (module := Examples.HelloWorld)}`runActions` needs a base case.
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
