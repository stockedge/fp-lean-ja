module
public import VersoManual
import FPLean.Examples


open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"

set_option verso.exampleModule "FelineLib"

example_module Examples.Cat

#doc (Manual) "実例：{lit}`cat`" =>
%%%
tag := "example-cat"
file := "Worked-Example___--cat"
%%%

Unix の標準ユーティリティである {lit}`cat` はいくつかのコマンドラインオプションと、それに続く0個以上の入力ファイルを受け付けます。ファイルが指定されないか、指定したファイルのうち1つがダッシュ（{lit}`-`）の場合、ファイルを読む代わりに標準入力を対応する入力として受け付けます。入力の内容は次々に標準出力に書き出されます。指定した入力ファイルが存在しない場合、そのことが標準エラー出力に表示されますが、{lit}`cat` は入力を連結し続けます。存在しない入力ファイルがあったとき、0以外の終了コードが返されます。

この節では、{lit}`feline` と呼ばれる {lit}`cat` の簡易版について説明します。一般的なバージョンの {lit}`cat` と異なり、{lit}`feline` は行番号表示や非印字文字の表示、ヘルプテキストの表示といった機能のコマンドラインオプションはありません。さらに、端末デバイスに関連付けられた標準入力から複数回読み込むこともできません。

この節で最大限の効果を得るには、自分自身でコードを書いてください。コード例をコピーペーストしてもかまいませんが、手書きで入力することを推奨します。そうすることで、コードを入力し、ミスから回復し、コンパイラからのフィードバックを解釈するという機械的なプロセスを学びやすくなります。

# はじめる
%%%
tag := "example-cat-start"
%%%

The first step in implementing {lit}`feline` is to create a package and decide how to organize the code.
In this case, because the program is so simple, all the code will be placed in {lit}`Main.lean`.
The first step is to run {lit}`lake new feline`.
Edit the Lakefile to remove the library, and delete the generated library code and the reference to it from {lit}`Main.lean`.
Once this has been done, {lit}`lakefile.toml` should contain:

```plainFile "feline/1/lakefile.toml"
name = "feline"
version = "0.1.0"
defaultTargets = ["feline"]

[[lean_exe]]
name = "feline"
root = "Main"
```

そして {lit}`Main.lean` も次のようになります：
```plainFile "feline/1/Main.lean"
def main : IO Unit :=
  IO.println s!"Hello, cats!"
```
あるいは、{lit}`lake new feline exe` を実行すると {lit}`lake` にライブラリセクションを含まないテンプレートを使用するように指示されるため、ファイルを編集する必要がなくなります。

Ensure that the code can be built by running {command feline1 "feline/1"}`lake build`.


# ストリームの連結
%%%
tag := "example-cat-streams"
%%%

Now that the basic skeleton of the program has been built, it's time to actually enter the code.
A proper implementation of {lit}`cat` can be used with infinite IO streams, such as {lit}`/dev/random`, which means that it can't read its input into memory before outputting it.
Furthermore, it should not work one character at a time, as this leads to frustratingly slow performance.
Instead, it's better to read contiguous blocks of data all at once, directing the data to the standard output one block at a time.

最初のステップはどのくらいの大きさのブロックを読み取るかを決めることです。簡単にするため、この実装では控えめに20キロバイトのブロックを使用します。{anchorName bufsize}`USize` は C 言語の {c}`size_t` に類似しており、すべての有効な配列サイズを表すのに十分な大きさの符号なし整数型です。
```module (anchor:=bufsize)
def bufsize : USize := 20 * 1024
```


## ストリーム
%%%
tag := "streams"
%%%

The main work of {lit}`feline` is done by {anchorName dump}`dump`, which reads input one block at a time, dumping the result to standard output, until the end of the input has been reached.
The end of the input is indicated by {anchorName dump}`read` returning an empty byte array:
```module (anchor:=dump)
partial def dump (stream : IO.FS.Stream) : IO Unit := do
  let buf ← stream.read bufsize
  if buf.isEmpty then
    pure ()
  else
    let stdout ← IO.getStdout
    stdout.write buf
    dump stream
```

{anchorName dump}`dump` 関数は {anchorTerm dump}`partial` 関数（部分関数）として宣言されています。これは、引数が即座に小さくならない入力に対して再帰的に自分自身を呼び出すためです。関数が部分関数として定義されると、Lean はその終了を証明する必要がなくなります。一方で、部分関数は無限ループを許容するため、Lean の論理が不健全になる可能性があり、正しさの証明が非常に困難になります。しかし、{anchorName dump}`dump` が終了することを証明する方法はありません。なぜなら、無限の入力（例えば {lit}`/dev/random` からの入力）は実際に終了しないからです。このような場合、関数を {anchorTerm dump}`partial` 関数として宣言する以外の選択肢はありません。

{anchorName dump}`IO.FS.Stream` 型は POSIX ストリームを返します。内部的には、各 POSIX ストリーム操作のフィールドを持つ構造体です。各操作は対応する操作を提供する IO アクションとして表現されます。

```anchor Stream (module := Examples.Cat)
structure Stream where
  flush   : IO Unit
  read    : USize → IO ByteArray
  write   : ByteArray → IO Unit
  getLine : IO String
  putStr  : String → IO Unit
  isTty   : BaseIO Bool
```

The type {anchorName Stream (module:=Examples.Cat)}`BaseIO` is a variant of {anchorName Stream (module:=Examples.Cat)}`IO` that rules out run-time errors.
The Lean compiler contains {anchorName Stream (module:=Examples.Cat)}`IO` actions (such as {anchorName dump}`IO.getStdout`, which is called in {anchorName dump}`dump`) to get streams that represent standard input, standard output, and standard error.
These are {anchorName Stream (module:=Examples.Cat)}`IO` actions rather than ordinary definitions because Lean allows these standard POSIX streams to be replaced in a process, which makes it easier to do things like capturing the output from a program into a string by writing a custom {anchorName dump}`IO.FS.Stream`.

The control flow in {anchorName dump}`dump` is essentially a {lit}`while` loop.
When {anchorName dump}`dump` is called, if the stream has reached the end of the file, {anchorTerm dump}`pure ()` terminates the function by returning the constructor for {anchorName dump}`Unit`.
If the stream has not yet reached the end of the file, one block is read, and its contents are written to {anchorName dump}`stdout`, after which {anchorName dump}`dump` calls itself directly.
The recursive calls continue until {anchorTerm dump}`stream.read` returns an empty byte array, which indicates the end of the file.

{anchorName dump}`dump` のように、{kw}`do` の中で {kw}`if` 式が使用される場合、{kw}`if` の各分岐には暗黙的に {kw}`do` が付与されます。つまり、{kw}`else` に続く一連の手順は、あたかも先頭に {kw}`do` があるかのような一連の {anchorName dump}`IO` アクションとして扱われます。また、{kw}`if` の分岐内で {kw}`let` によって導入された名前は、それぞれの分岐内でのみ有効であり、{kw}`if` の外側ではスコープに入らないことに注意してください。

{anchorName dump}`dump` を呼び出してもスタック領域が不足する心配はありません。これは、再帰呼び出しが関数内での最後の処理として実行され、その結果が直接返されるだけで、追加の操作や計算が行われないためです。このような再帰は_末尾再帰_（tail recursion）と呼ばれ、{ref "tail-recursion"}[この本の後半]でより詳しく説明されています。また、コンパイルされたコードが状態を保持する必要がないため、Lean コンパイラはこの再帰呼び出しを単なるジャンプ命令に変換できます。

If {lit}`feline` only redirected standard input to standard output, then {anchorName dump}`dump` would be sufficient.
However, it also needs to be able to open files that are provided as command-line arguments and emit their contents.
When its argument is the name of a file that exists, {anchorName fileStream}`fileStream` returns a stream that reads the file's contents.
When the argument is not a file, {anchorName fileStream}`fileStream` emits an error and returns {anchorName fileStream}`none`.
```module (anchor:=fileStream)
def fileStream (filename : System.FilePath) : IO (Option IO.FS.Stream) := do
  let fileExists ← filename.pathExists
  if not fileExists then
    let stderr ← IO.getStderr
    stderr.putStrLn s!"File not found: {filename}"
    pure none
  else
    let handle ← IO.FS.Handle.mk filename IO.FS.Mode.read
    pure (some (IO.FS.Stream.ofHandle handle))
```

ファイルをストリームとして開くには、2つのステップが必要です。まず、ファイルを読み取りモードで開くことでファイルハンドルが作成されます。Lean のファイルハンドルは、基盤となるファイルディスクリプタを追跡します。ファイルハンドル値への参照がなくなると、ファイナライザがファイルディスクリプタを閉じます。次に、そのファイルハンドルに POSIX ストリームと同じインターフェースを与えます。これは {anchorName fileStream}`IO.FS.Stream.ofHandle` を使用して行われます。この関数は、{anchorName Names}`Stream` 構造体の各フィールドに、ファイルハンドル上で動作する対応する {anchorName fileStream}`IO` アクションを埋め込みます。

## 入力の処理
%%%
tag := "handling-input"
%%%

{lit}`feline` のメインループは、もう一つの末尾再帰関数である {anchorName process}`process` です。{anchorName process}`process` は、入力のいずれかが読み取れなかった場合にゼロではない終了コードを返すため、プログラム全体の現在の終了コードを表す {anchorName process}`exitCode` を引数として受け取ります。さらに、処理する入力ファイルのリストも引数として受け取ります。
```module (anchor:=process)
def process (exitCode : UInt32) (args : List String) : IO UInt32 := do
  match args with
  | [] => pure exitCode
  | "-" :: args =>
    let stdin ← IO.getStdin
    dump stdin
    process exitCode args
  | filename :: args =>
    let stream ← fileStream ⟨filename⟩
    match stream with
    | none =>
      process 1 args
    | some stream =>
      dump stream
      process exitCode args
```

{kw}`if` と同様に、{kw}`do` の中で使用される {kw}`match` の各分岐には、暗黙的にそれぞれ独自の {kw}`do` が付与されます。

ここでは3つの可能性があります。1つ目は、処理するファイルがもう残っていない場合で、このとき {anchorName process}`process` はエラーコードを変更せずにそのまま返します。2つ目は、指定されたファイル名が {anchorTerm process}`"-"` の場合で、このとき {anchorName process}`process` は標準入力の内容をダンプした後、残りのファイル名を処理します。3つ目は、実際のファイル名が指定された場合です。このときは {anchorName process}`fileStream` を使用してそのファイルを POSIX ストリームとして開こうとします。引数は {lit}`⟨ ... ⟩` で囲まれていますが、これは {anchorName Names}`FilePath` が文字列を含む単一フィールドの構造体だからです。もしファイルが開けなかった場合、そのファイルはスキップされ、{anchorName process}`process` の再帰呼び出しで終了コードが {anchorTerm process}`1` に設定されます。ファイルが開けた場合、ファイルの内容がダンプされ、その後の {anchorName process}`process` の再帰呼び出しでは終了コードは変更されません。

{anchorName process}`process` は構造的に再帰であるため、{kw}`partial` としてマークする必要はありません。すべての Lean のリストは有限で、各再帰呼び出しには入力リストの末尾が渡されます。そのため、{anchorName process}`process` は終了しないことはありません。

## Main の処理
%%%
tag := "example-cat-main"
%%%

The final step is to write the {anchorName main}`main` action.
Unlike prior examples, {anchorName main}`main` in {lit}`feline` is a function.
In Lean, {anchorName main}`main` can have one of three types:
 * {anchorTerm Names}`main : IO Unit` corresponds to programs that cannot read their command-line arguments and always indicate success with an exit code of {anchorTerm Names}`0`,
 * {anchorTerm Names}`main : IO UInt32` corresponds to {c}`int main(void)` in C, for programs without arguments that return exit codes, and
 * {anchorTerm Names}`main : List String → IO UInt32` corresponds to {c}`int main(int argc, char **argv)` in C, for programs that take arguments and signal success or failure.

引数がない場合、{lit}`feline` は標準入力から読み取るようにします。このとき、{anchorTerm main}`"-"` 引数が1つ渡されたかのように扱います。引数が提供されている場合は、それぞれの引数を順番に処理します。
```module (anchor:=main)
def main (args : List String) : IO UInt32 :=
  match args with
  | [] => process 0 ["-"]
  | _ =>  process 0 args
```

# ニャー！
%%%
tag := "example-cat-running"
%%%

:::paragraph
To check whether {lit}`feline` works, the first step is to build it with {command feline2 "feline/2"}`lake build`.
First off, when called without arguments, it should emit what it receives from standard input.
Check that
```command feline2 "feline/2" (shell := true)
echo "It works!" | lake exe feline
```
emits {commandOut feline2}`echo "It works!" | lake exe feline`.
:::

:::paragraph
次に、引数を渡して呼び出すと、それらのファイルの内容が出力されるはずです。例えば {lit}`test1.txt` が、
```plainFile "feline/2/test1.txt"
It's time to find a warm spot
```

として、{lit}`test2.txt` が、
```plainFile "feline/2/test2.txt"
and curl up!
```

のとき、次のコマンドを実行すると、

{command feline2 "feline/2" "lake exe feline test1.txt test2.txt"}

以下のような出力になるはずです。
```commandOut feline2 "lake exe feline test1.txt test2.txt"
It's time to find a warm spot
and curl up!
```
:::

最後に、{lit}`-` の引数が適切に処理されることを確認します。
```command feline2 "feline/2" (shell := true)
echo "and purr" | lake exe feline test1.txt - test2.txt
```

結果は次のようになるはずです。
```commandOut feline2 "echo \"and purr\" | lake exe feline test1.txt - test2.txt"
It's time to find a warm spot
and purr
and curl up!
```


# 演習問題
%%%
tag := "example-cat-exercise"
%%%

Extend {lit}`feline` with support for usage information.
The extended version should accept a command-line argument {lit}`--help` that causes documentation about the available command-line options to be written to standard output.
