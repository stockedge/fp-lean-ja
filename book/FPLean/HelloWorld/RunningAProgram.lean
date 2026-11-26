module
public import VersoManual
import FPLean.Examples


open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"

set_option verso.exampleModule "HelloName"

example_module Hello

#doc (Manual) "プログラムの実行" =>
%%%
tag := "running-a-program"
file := "Running-a-Program"
%%%

:::paragraph
Lean プログラムを実行する最も簡単な方法は、Lean の実行ファイルに {lit}`--run` オプションを使用することです。{lit}`Hello.lean` という名前のファイルを作成し、以下の内容を入力してみましょう。

```module (module:=Hello)
def main : IO Unit := IO.println "Hello, world!"
```
:::

:::paragraph
次に、コマンドラインから以下を実行してください。

{command hello "simple-hello" "lean --run Hello.lean"}

The program displays {commandOut hello}`lean --run Hello.lean` and exits.
:::



# 挨拶の構造
%%%
tag := "hello-world-parts"
%%%

Lean を {lit}`--run` オプション付きで実行すると、プログラムの {lit}`main` 定義が呼び出されます。コマンドライン引数を取らないプログラムの場合、{moduleName (module := Hello)}`main` の型は {moduleTerm}`IO Unit` であるべきです。この型には矢印（{lit}`→`）が含まれていません。これは {moduleName (module := Hello)}`main` が関数でないことを意味します。つまり、{moduleTerm}`main` は副作用を持つ関数ではなく、実行される作用の説明から成り立っています。

As discussed in {ref "polymorphism"}[the preceding chapter], {moduleTerm}`Unit` is the simplest inductive type.
It has a single constructor called {moduleTerm}`unit` that takes no arguments.
Languages in the C tradition have a notion of a {CSharp}`void` function that does not return any value at all.
In Lean, all functions take an argument and return a value, and the lack of interesting arguments or return values can be signaled by using the {moduleTerm}`Unit` type instead.
If {moduleTerm}`Bool` represents a single bit of information, {moduleTerm}`Unit` represents zero bits of information.

{moduleTerm}`IO α` is the type of a program that, when executed, will either throw an exception or return a value of type {moduleTerm}`α`.
During execution, this program may have side effects.
These programs are referred to as {moduleTerm}`IO` _actions_.
Lean distinguishes between _evaluation_ of expressions, which strictly adheres to the mathematical model of substitution of values for variables and reduction of sub-expressions without side effects, and _execution_ of {anchorTerm sig}`IO` actions, which rely on an external system to interact with the world.
{moduleTerm}`IO.println` is a function from strings to {moduleTerm}`IO` actions that, when executed, write the given string to standard output.
Because this action doesn't read any interesting information from the environment in the process of emitting the string, {moduleTerm}`IO.println` has type {moduleTerm}`String → IO Unit`.
If it did return something interesting, then that would be indicated by the {moduleTerm}`IO` action having a type other than {moduleTerm}`Unit`.



# 関数型プログラミングと作用
%%%
tag := "fp-effects"
%%%

Lean の計算モデルは数学的な式の評価に基づいています。変数は正確に1つの値を持ち、時間が経っても変化することはありません。式を評価した結果も変わることがなく、同じ式を評価するたびに常に同じ結果が得られます。

一方で、実用上プログラムは世界と相互作用する必要があります。入力や出力を行わないプログラムは、ユーザからデータを要求したり、ディスクにファイルを作成したり、ネットワーク接続を開いたりすることはできません。Lean は Lean 自身で記述されていますが、Lean コンパイラはファイルを読み込んだり、ファイルを作成したり、テキストエディタと対話したりします。ファイルの内容は時間によって変化しうるにも関わらず、「同じ式は常に同じ結果を返す」ような言語で、どうやって「ファイルをディスクから読み込む」というプログラムを実現しているのでしょうか？

この明らかな矛盾は、副作用について少し異なる考え方をすることで解決できます。とあるカフェを想像してみてください。コーヒーとサンドイッチを販売していて、従業員が2人います。このカフェには2人の従業員がいます。注文された料理を作るコックと、客と話して注文を取るカウンターの従業員の2人です。コックは不愛想な人物で、外の世界と接触したくないというのが本音ですが、そのカフェの名物である料理とドリンクを一貫して提供するのはとても得意です。しかし、そのためにはコックには平穏と静けさが必要で、会話で邪魔されてはいけません。カウンターの従業員はフレンドリーな人間ですが、キッチンの仕事は全くできません。客はカウンターの従業員と話し、カウンターの従業員はすべての調理をコックに任せます。コックが客に質問がある場合（アレルギーの確認など）、カウンターの従業員に小さなメモを送り、その従業員が客とやり取りし、返事を書いたメモをコックに返します。

これは例え話で、コックは Lean 言語を表しています。注文が入ると、コックは一貫して注文されたものを忠実に提供します。カウンターの従業員は、世界と相互作用する周囲のランタイムシステムです。支払いを受け取り、食事を運び、お客さんと話をします。2人の従業員は協力して、レストランのすべての機能を提供しますが、彼らの責任は分かれており、それぞれが得意なタスクを実行します。客を遠ざけることでコックが本当においしいコーヒーやサンドイッチを作ることに集中できるのと同じように、Lean は副作用を隔離することで、プログラムを正式な数学的証明の一部として使うことができます。副作用がないことには、プログラムが理解しやすくなるという利点もあります。コンポーネント間の微妙な結合を生み出す隠れた状態変化がないため、プログラムを互いに切り離された部分の集まりとして理解できるからです。コックのメモは、Lean 式を評価して生成される {moduleTerm}`IO` アクションを表し、カウンターの従業員の返事は、実行結果から渡される値です。

This model of side effects is quite similar to how the overall aggregate of the Lean language, its compiler, and its run-time system (RTS) work.
Primitives in the run-time system, written in C, implement all the basic effects.
When running a program, the RTS invokes the {moduleTerm}`main` action, which returns new {moduleTerm}`IO` actions to the RTS for execution.
The RTS executes these actions, delegating to the user's Lean code to carry out computations.
From the internal perspective of Lean, programs are free of side effects, and {moduleTerm}`IO` actions are just descriptions of tasks to be carried out.
From the external perspective of the program's user, there is a layer of side effects that create an interface to the program's core logic.


# 現実世界の関数型プログラミング
%%%
tag := "fp-world-passing"
%%%


The other useful way to think about side effects in Lean is by considering {moduleTerm}`IO` actions to be functions that take the entire world as an argument and return a value paired with a new world.
In this case, reading a line of text from standard input _is_ a pure function, because a different world is provided as an argument each time.
Writing a line of text to standard output is a pure function, because the world that the function returns is different from the one that it began with.
Programs do need to be careful to never re-use the world, nor to fail to return a new world—this would amount to time travel or the end of the world, after all.
Careful abstraction boundaries can make this style of programming safe.
If every primitive {moduleTerm}`IO` action accepts one world and returns a new one, and they can only be combined with tools that preserve this invariant, then the problem cannot occur.

このモデルは実装できません。結局のところ、宇宙全体を Lean の値に変えてメモリに配置することはできません。ただし、このモデルのバリエーションを、世界を表す抽象トークンを使用して実装することは可能です。プログラムが開始するとき、世界のトークンが渡されます。その後、このトークンは IO プリミティブに渡され、返されたトークンも同様に次のステップに渡されます。プログラムの終了時には、トークンは OS に返されます。

この副作用のモデルは、Lean 内部で RTS によって実行されるタスクの説明としての {moduleTerm}`IO` アクションがどのように表現されているかを良く説明しています。実際の世界を変える関数は抽象性の壁の背後に隠れています。しかし、実際のプログラムは通常、1つだけでなく一連の作用から成り立っています。プログラムが複数の作用を利用できるようにするために、Lean には {kw}`do` 記法と呼ばれるサブ言語があり、プリミティブな {moduleTerm}`IO` アクションを安全に組み合わせて、より大きく有用なプログラムを作ることができます。

# {anchorName all}`IO` アクションの結合
%%%
tag := "combining-io-actions"
%%%

ほとんどの有用なプログラムは、出力を生成するだけでなく、入力を受け付けます。さらに、入力データをもとに計算を行い、決定を下すこともあります。次のプログラム、{lit}`HelloName.lean` は、ユーザに名前を尋ね、それから挨拶をします。

```module (anchor:=all)
def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout

  stdout.putStrLn "How would you like to be addressed?"
  let input ← stdin.getLine
  let name := input.dropEndWhile Char.isWhitespace

  stdout.putStrLn s!"Hello, {name}!"
```

このプログラムでは、{anchorName all}`main` アクションは {kw}`do` ブロックで構成されています。do ブロックには、一連の_文_(statement)が含まれています。それぞれの文は、{kw}`let` によるローカル変数の定義だったり、実行されるアクションであったりします。SQL がデータベースと対話するための特別な目的の言語と考えることができるように、{kw}`do` 構文は、Lean 内で命令型プログラムをモデル化するための専用のサブ言語だと考えることができます。{kw}`do` ブロックで構築された {anchorName all}`IO` アクションは、文を順番に実行することで実行されます。

このプログラムは、前のプログラムと同じ方法で実行できます。

{commandLine}`lean --run HelloName.lean`

ユーザが {lit}`David` と応答する場合、プログラムとの対話セッションが次のように表示されます。

```interaction helloName "hello-name" -showCommand
{ command := "lean", args := #["--run", "HelloName.lean"],
  script := #[
    .expect "How would you like to be addressed?",
    .send "David",
    .expect "Hello, David!",
    .exitCode 0] }
---
< How would you like to be addressed?
> David
< Hello, David!
```

型のシグネチャ行は、{lit}`Hello.lean` のものと同じです。
```module (anchor:=sig)
def main : IO Unit := do
```
The only difference is that it ends with the keyword {moduleTerm}`do`, which initiates a sequence of commands.
Each indented line following the keyword {kw}`do` is part of the same sequence of commands.

最初の2行は、次のように記載されています。
```module (anchor:=setup)
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
```

retrieve the {moduleTerm (anchor := setup)}`stdin` and {moduleTerm (anchor := setup)}`stdout` handles by executing the library actions {moduleTerm (anchor := setup)}`IO.getStdin` and {moduleTerm (anchor := setup)}`IO.getStdout`, respectively.
In a {moduleTerm}`do` block, {moduleTerm}`let` has a slightly different meaning than in an ordinary expression.
Ordinarily, the local definition in a {moduleTerm}`let` can be used in just one expression, which immediately follows the local definition.
In a {moduleTerm}`do` block, local bindings introduced by {moduleTerm}`let` are available in all statements in the remainder of the {moduleTerm}`do` block, rather than just the next one.
Additionally, {moduleTerm}`let` typically connects the name being defined to its definition using {lit}`:=`, while some {moduleTerm}`let` bindings in {moduleTerm}`do` use a left arrow ({lit}`←` or {lit}`<-`) instead.
Using an arrow means that the value of the expression is an {moduleTerm}`IO` action that should be executed, with the result of the action saved in the local variable.
In other words, if the expression to the right of the arrow has type {moduleTerm}`IO α`, then the variable has type {moduleTerm}`α` in the remainder of the {moduleTerm}`do` block.
{moduleTerm (anchor := setup)}`IO.getStdin` and {moduleTerm (anchor := setup)}`IO.getStdout` are {moduleTerm (anchor := sig)}`IO` actions in order to allow {moduleTerm (anchor := setup)}`stdin` and {moduleTerm (anchor := setup)}`stdout` to be locally overridden in a program, which can be convenient.
If they were global variables as in C, then there would be no meaningful way to override them, but {moduleName}`IO` actions can return different values each time they are executed.

{moduleTerm}`do` ブロックの次の部分は、ユーザに名前を尋ねます。

```module (anchor:=question)
  stdout.putStrLn "How would you like to be addressed?"
  let input ← stdin.getLine
  let name := input.dropEndWhile Char.isWhitespace
```

The first line writes the question to {moduleTerm (anchor := setup)}`stdout`, the second line requests input from {moduleTerm (anchor := setup)}`stdin`, and the third line removes the trailing newline (plus any other trailing whitespace) from the input line.
The definition of {moduleTerm (anchor := question)}`name` uses {lit}`:=`, rather than {lit}`←`, because {moduleTerm}`String.dropEndWhile` is an ordinary function on strings, rather than an {moduleTerm (anchor := sig)}`IO` action.

最後に、プログラムの最終行は以下のようなものです。
```module (anchor:=answer)
  stdout.putStrLn s!"Hello, {name}!"
```

ここでは{ref "string-interpolation"}[文字列補間]を使って、与えられた名前を挨拶の文字列に挿入し、その結果を {moduleTerm (anchor := setup)}`stdout` に書き込んでいます。
