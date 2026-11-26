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
Lean プログラムを実行する最も簡単な方法は、Lean の実行可能ファイルに {lit}`--run` オプションを使用することです。{lit}`Hello.lean` という名前のファイルを作成し、以下の内容を入力してみましょう。

```module (module:=Hello)
def main : IO Unit := IO.println "Hello, world!"
```
:::

:::paragraph
次に、コマンドラインから以下を実行してください。

{command hello "simple-hello" "lean --run Hello.lean"}

このプログラムは {commandOut hello}`lean --run Hello.lean` を表示して終了します。
:::



# 挨拶の構造
%%%
tag := "hello-world-parts"
%%%

Lean を {lit}`--run` オプション付きで実行すると、プログラムの {lit}`main` 定義が呼び出されます。コマンドライン引数を取らないプログラムの場合、{moduleName (module := Hello)}`main` の型は {moduleTerm}`IO Unit` であるべきです。この型には矢印（{lit}`→`）が含まれていません。これは {moduleName (module := Hello)}`main` が関数でないことを意味します。つまり、{moduleTerm}`main` は副作用を持つ関数ではなく、実行される作用の説明から成り立っています。

{ref "polymorphism"}[前の章]で議論したように、{moduleTerm}`Unit` は最も単純な帰納型です。この型のコンストラクタは一つだけで、{moduleTerm}`unit` という引数を取らない関数です。C言語系のプログラミング言語には、何の値も返さない {CSharp}`void` 関数の概念があります。一方 Lean では、すべての関数が引数を取り、値を返します。引数や返り値がないことは、代わりに {moduleTerm}`Unit` 型を使用して示すことができます。{moduleTerm}`Bool` が1ビットの情報を表すなら、{moduleTerm}`Unit` が表すのは0ビットの情報です。

{moduleTerm}`IO α` は、「実行されると型 {moduleTerm}`α` の値を返すか、または例外をスローするようなプログラム」の型です。このプログラムは、実行中に副作用を発生させる可能性があり、_{moduleTerm}`IO` アクション_と呼ばれます。Lean は、変数への値の代入と副作用のない部分式の簡約という数学的モデルに厳密に従う「式の_評価_」と、外部システムに依存して世界と相互作用する「{anchorTerm sig}`IO` アクションの_実行_」を区別します。{moduleTerm}`IO.println` は文字列から {moduleTerm}`IO` アクションへの関数で、実行すると指定された文字列を標準出力に書き込みます。このアクションは文字列を出力する過程で環境から情報を読み取らないため、{moduleTerm}`IO.println` の型は {moduleTerm}`String → IO Unit` です。もし何か値を返すなら、{moduleTerm}`IO` アクションの型は {moduleTerm}`Unit` ではなくなります。



# 関数型プログラミングと作用
%%%
tag := "fp-effects"
%%%

Lean の計算モデルは数学的な式の評価に基づいています。変数は正確に1つの値を持ち、時間が経っても変化することはありません。式を評価した結果も変わることがなく、同じ式を評価するたびに常に同じ結果が得られます。

一方で、実用上プログラムは世界と相互作用する必要があります。入力や出力を行わないプログラムは、ユーザからデータを要求したり、ディスクにファイルを作成したり、ネットワーク接続を開いたりすることはできません。Lean は Lean 自身で記述されていますが、Lean コンパイラはファイルを読み込んだり、ファイルを作成したり、テキストエディタと対話したりします。ファイルの内容は時間によって変化しうるにも関わらず、「同じ式は常に同じ結果を返す」ような言語で、どうやって「ファイルをディスクから読み込む」というプログラムを実現しているのでしょうか？

この明らかな矛盾は、副作用について少し異なる考え方をすることで解決できます。とあるカフェを想像してみてください。コーヒーとサンドイッチを販売していて、従業員が2人います。このカフェには2人の従業員がいます。注文された料理を作るコックと、客と話して注文を取るカウンターの従業員の2人です。コックは不愛想な人物で、外の世界と接触したくないというのが本音ですが、そのカフェの名物である料理とドリンクを一貫して提供するのはとても得意です。しかし、そのためにはコックには平穏と静けさが必要で、会話で邪魔されてはいけません。カウンターの従業員はフレンドリーな人間ですが、キッチンの仕事は全くできません。客はカウンターの従業員と話し、カウンターの従業員はすべての調理をコックに任せます。コックが客に質問がある場合（アレルギーの確認など）、カウンターの従業員に小さなメモを送り、その従業員が客とやり取りし、返事を書いたメモをコックに返します。

これは例え話で、コックは Lean 言語を表しています。注文が入ると、コックは一貫して注文されたものを忠実に提供します。カウンターの従業員は、世界と相互作用する周囲のランタイムシステムです。支払いを受け取り、食事を運び、お客さんと話をします。2人の従業員は協力して、レストランのすべての機能を提供しますが、彼らの責任は分かれており、それぞれが得意なタスクを実行します。客を遠ざけることでコックが本当においしいコーヒーやサンドイッチを作ることに集中できるのと同じように、Lean は副作用を隔離することで、プログラムを正式な数学的証明の一部として使うことができます。副作用がないことには、プログラムが理解しやすくなるという利点もあります。コンポーネント間の微妙な結合を生み出す隠れた状態変化がないため、プログラムを互いに切り離された部分の集まりとして理解できるからです。コックのメモは、Lean 式を評価して生成される {moduleTerm}`IO` アクションを表し、カウンターの従業員の返事は、実行結果から渡される値です。

この副作用のモデルは、Lean 言語全体、コンパイラ、およびランタイムシステム（RTS）の総合的な動作方法とかなり類似しています。ランタイムシステム内のプリミティブな部分はCで書かれており、すべての基本的な作用を実装しています。プログラムを実行する際、RTS は {moduleTerm}`main` アクションを呼び出します。呼び出されたアクションは、実行されるべき新しい {moduleTerm}`IO` アクションを RTS に返します。RTS はこれらのアクションを実行し、ユーザの Lean コードに計算を実行させます。Lean という内部の視点からは、プログラムに副作用はなく、{moduleTerm}`IO` アクションは実行されるべきタスクの説明にすぎません。プログラムのユーザという外部の視点からは、副作用のレイヤが存在していて、プログラムのコアロジックへのインターフェースを形成しているように見えます。


# 現実世界の関数型プログラミング
%%%
tag := "fp-world-passing"
%%%


Lean における副作用について考えるもう一つの有用な方法は、{moduleTerm}`IO` アクションを、世界全体を引数として受け取り、値と新しい世界の組を返す関数と考えることです。この場合、標準入力からテキストを読み取ることは純粋な関数です。なぜなら、異なる世界が引数として都度渡されるからです。標準出力にテキストを書き込むことも純粋な関数です。なぜなら、関数が返す世界は実行開始時のものと異なるからです。プログラムは世界を再利用しないように、新しい世界を返し損ねないように、よくよく注意する必要があります。それは結局、タイムトラベルまたは世界の終了を意味するからです。注意深い抽象化で副作用を隔離することにより、安全なプログラミングスタイルを実現しています。世界が与えられたら常に新しい世界を返すようなプリミティブ {moduleTerm}`IO` アクションを、その条件を保つツールとだけ組み合わせている限り、問題は発生しないのです。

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
唯一の違いは、キーワード {moduleTerm}`do` で終わることです。このキーワードはコマンドのシーケンスを開始します。キーワード {kw}`do` に続くインデントされた各行は、同じ一連のコマンドの一部です。

最初の2行は、次のように記載されています。
```module (anchor:=setup)
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
```

これらの行は、ライブラリアクション {moduleTerm (anchor := setup)}`IO.getStdin` および {moduleTerm (anchor := setup)}`IO.getStdout` を実行して {moduleTerm (anchor := setup)}`stdin` と {moduleTerm (anchor := setup)}`stdout` のハンドルを取得します。{moduleTerm}`do` ブロックの中の {moduleTerm}`let` は、通常の式とはやや異なる意味を持ちます。通常、{moduleTerm}`let` で導入されたローカル定義は、すぐにそのローカル定義に続く式でしか使用できません。{moduleTerm}`do` ブロックでは、{moduleTerm}`let` によって導入されたローカル束縛は、次の式だけでなく、{moduleTerm}`do` ブロックの残りのすべての文で使用できます。さらに、通常 {moduleTerm}`let` は {lit}`:=` を使って定義される名前とその定義を結びつけますが、{moduleTerm}`do` 内部の {moduleTerm}`let` 束縛においては、代わりに左矢印（{lit}`←` または {lit}`<-`）を使うことがあります。矢印を使用するということは、式の値が {moduleTerm}`IO` アクションであり、そのアクションの実行結果をローカル変数に保存するということを意味します。言い換えれば、矢印の右側の式が型 {moduleTerm}`IO α` を持つ場合、その変数は {moduleTerm}`do` ブロックの残りの部分で型 {moduleTerm}`α` を持ちます。{moduleTerm (anchor := setup)}`IO.getStdin` および {moduleTerm (anchor := setup)}`IO.getStdout` は {moduleTerm (anchor := setup)}`stdin` と {moduleTerm (anchor := setup)}`stdout` をプログラム内でローカルに上書きできるようにするための便利な {moduleTerm (anchor := sig)}`IO` アクションです。C 言語のようにそれらがグローバル変数であったら、これを上書きすることはできませんが、{moduleName}`IO` アクションなら実行ごとに異なる値を返すことができます。

{moduleTerm}`do` ブロックの次の部分は、ユーザに名前を尋ねます。

```module (anchor:=question)
  stdout.putStrLn "How would you like to be addressed?"
  let input ← stdin.getLine
  let name := input.dropEndWhile Char.isWhitespace
```

最初の行は質問を {moduleTerm (anchor := setup)}`stdout` に書き込み、2番目の行は {moduleTerm (anchor := setup)}`stdin` から入力をリクエストし、3番目の行は入力行から末尾の改行（および末尾の空白）を削除します。{moduleTerm (anchor := question)}`name` の定義では、{moduleTerm}`String.dropEndWhile` は {moduleTerm (anchor := sig)}`IO` アクションではなく、通常の文字列関数であるため、{lit}`←` ではなく {lit}`:=` を使用しています。

最後に、プログラムの最終行は以下のようなものです。
```module (anchor:=answer)
  stdout.putStrLn s!"Hello, {name}!"
```

ここでは{ref "string-interpolation"}[文字列補間]を使って、与えられた名前を挨拶の文字列に挿入し、その結果を {moduleTerm (anchor := setup)}`stdout` に書き込んでいます。
