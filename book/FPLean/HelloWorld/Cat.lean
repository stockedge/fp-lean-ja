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

{lit}`feline` を実装する最初のステップは、パッケージを作成し、コードの構成を決めることです。今回はプログラムが非常にシンプルなので、すべてのコードを {lit}`Main.lean` に配置します。まずは {lit}`lake new feline` を実行します。次に、Lakefile を編集してライブラリを削除します。また、生成されたライブラリコードを削除し、{lit}`Main.lean` にあるそれへの参照も削除します。この作業が終わると、{lit}`lakefile.toml` の内容は次のようになっているはずです。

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

{command feline1 "feline/1"}`lake build` を実行してコードがビルドできることを確認してください。


# ストリームの連結
%%%
tag := "example-cat-streams"
%%%

プログラムの基本的な骨組みができたので、実際にコードを入力するときがきました。{lit}`cat` の適切な実装は {lit}`/dev/random` のような無限の IO ストリームに使うことができます。これは出力する前に入力をメモリに読み込むことができないことを意味します。さらに、一度に1文字ずつ処理すべきではありません。これは非常に遅いパフォーマンスにつながるためです。代わりに、一度に連続したデータブロックを読み取り、そのデータを標準出力に1ブロックずつ送るのがよいでしょう。

最初のステップはどのくらいの大きさのブロックを読み取るかを決めることです。簡単にするため、この実装では控えめに20キロバイトのブロックを使用します。{anchorName bufsize}`USize` は C 言語の {c}`size_t` に類似しており、すべての有効な配列サイズを表すのに十分な大きさの符号なし整数型です。
```module (anchor:=bufsize)
def bufsize : USize := 20 * 1024
```


## ストリーム
%%%
tag := "streams"
%%%

{lit}`feline` の主な処理は {anchorName dump}`dump` によって行われます。一度に1ブロックずつ入力を読み込み、その結果を標準出力に出力し、入力の終わりに達するまでこれを繰り返します。入力の終わりは、{anchorName dump}`read` が空のバイト配列を返すことで示されます。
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

{anchorName Stream (module:=Examples.Cat)}`BaseIO` 型は、実行時エラーを排除した {anchorName Stream (module:=Examples.Cat)}`IO` の一種です。Lean コンパイラには、標準入力、標準出力、標準エラー出力を表すストリームを取得するための {anchorName Stream (module:=Examples.Cat)}`IO` アクションが含まれています（例えば {anchorName dump}`dump` で呼び出される {anchorName dump}`IO.getStdout`）。これらは通常の定義ではなく {anchorName Stream (module:=Examples.Cat)}`IO` アクションである理由は、Lean がプロセス内でこれらの標準 POSIX ストリームを置き換えることを許可しているためです。これにより、カスタムの {anchorName dump}`IO.FS.Stream` を作成してプログラムの出力を文字列にキャプチャするなどの操作が容易になります。

{anchorName dump}`dump` の制御フローは本質的には {lit}`while` ループです。{anchorName dump}`dump` が呼び出されたとき、もしストリームがファイルの終端に達していたなら、{anchorTerm dump}`pure ()` によって関数が終了します。このとき、{anchorName dump}`Unit` のコンストラクタを返します。ストリームがファイルの終端に達していない場合は、1ブロック分のデータが読み込まれ、その内容が標準出力（{anchorName dump}`stdout`）に書き出されます。その後、{anchorName dump}`dump` は再帰的に自分自身を呼び出します。この再帰呼び出しは、{anchorTerm dump}`stream.read` が空のバイト配列を返すまで続きます。空のバイト配列が返されることは、ファイルの終端を意味します。

{anchorName dump}`dump` のように、{kw}`do` の中で {kw}`if` 式が使用される場合、{kw}`if` の各分岐には暗黙的に {kw}`do` が付与されます。つまり、{kw}`else` に続く一連の手順は、あたかも先頭に {kw}`do` があるかのような一連の {anchorName dump}`IO` アクションとして扱われます。また、{kw}`if` の分岐内で {kw}`let` によって導入された名前は、それぞれの分岐内でのみ有効であり、{kw}`if` の外側ではスコープに入らないことに注意してください。

{anchorName dump}`dump` を呼び出してもスタック領域が不足する心配はありません。これは、再帰呼び出しが関数内での最後の処理として実行され、その結果が直接返されるだけで、追加の操作や計算が行われないためです。このような再帰は_末尾再帰_（tail recursion）と呼ばれ、{ref "tail-recursion"}[この本の後半]でより詳しく説明されています。また、コンパイルされたコードが状態を保持する必要がないため、Lean コンパイラはこの再帰呼び出しを単なるジャンプ命令に変換できます。

{lit}`feline` が単に標準入力を標準出力にリダイレクトするだけであれば、{anchorName dump}`dump` だけで十分です。しかし、コマンドライン引数として与えられたファイルを開き、その内容を出力する機能も必要です。引数が存在するファイル名である場合、{anchorName fileStream}`fileStream` はそのファイルの内容を読み取るストリームを返します。一方で、引数がファイルではない場合、{anchorName fileStream}`fileStream` はエラーを出力し、{anchorName fileStream}`none` を返します。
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

最後のステップは {anchorName main}`main` アクションを記述することです。以前の例とは異なり、{lit}`feline` の {anchorName main}`main` は関数です。Lean における {anchorName main}`main` には、次の3つの種類があります：
 * {anchorTerm Names}`main : IO Unit` は、コマンドライン引数を読み取ることができず、常に終了コード {anchorTerm Names}`0` で成功を示すプログラムに対応します。
 * {anchorTerm Names}`main : IO UInt32` は、C 言語の {c}`int main(void)` に対応し、引数をとらず終了コードを返します。
 * 引数を取り、成功または失敗を知らせるプログラムでは、{anchorTerm Names}`main : List String → IO UInt32` は C言語の {c}`int main(int argc, char **argv)` に相当します。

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
{lit}`feline` が正しく動作するか確認するための最初のステップは、コマンドラインで {command feline2 "feline/2"}`lake build` を実行してビルドすることです。まず、引数なしで呼び出した場合、標準入力から受け取った内容をそのまま出力するはずです。次のように実行すると、
```command feline2 "feline/2" (shell := true)
echo "It works!" | lake exe feline
```
{commandOut feline2}`echo "It works!" | lake exe feline` が出力されます。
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

{lit}`feline` が使用方法の情報をサポートするように拡張しましょう。拡張したバージョンでは、{lit}`--help` 引数を受け取るようにします。この引数が渡された場合、使用できるコマンドラインオプションについてのドキュメントが標準出力に表示されるようにします。
