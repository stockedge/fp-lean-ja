module
public import VersoManual
import FPLean.Examples


open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples/second-lake/greeting"
set_option verso.exampleModule "Main"

#doc (Manual) "プロジェクトの開始" =>
%%%
tag := "starting-a-project"
file := "Starting-a-Project"
%%%

Lean で書かれたプログラムが本格的になるにつれて，Ahead-Of-Time コンパイラベースのワークフローが魅力的になってきます．ほかの言語と同様に，Lean にも複数ファイルのパッケージのビルドと依存関係の管理のためのツールがあります．Lean の標準的なビルドツールは Lake（Lean Make の略）と呼ばれます。Lake は通常、依存関係を宣言的に指定し、ビルドする内容を記述する TOML ファイルを使って設定します。高度なユースケースでは、Lake を Lean 自体で設定することもできます。

# 最初のステップ
%%%
tag := "lake-new"
%%%


Lake を使用するプロジェクトを開始するには、{command lake "first-lake"}`lake new greeting` コマンドを使用します。ただし、{lit}`greeting` というファイルやディレクトリがまだ存在しないディレクトリで実行してください。これにより、以下のファイルを含む {lit}`greeting` というディレクトリが作成されます：

 * {lit}`Main.lean` は Lean コンパイラが {lit}`main` アクションを探すファイルです．
 * {lit}`Greeting.lean` と {lit}`Greeting/Basic.lean` はプログラムのサポートライブラリの足場です．
 * {lit}`lakefile.toml` には、{lit}`lake` がアプリケーションをビルドするために必要な設定が含まれています。
 * {lit}`lean-toolchain` は プロジェクトに使用される Lean の特定のバージョンの識別子を含みます．

さらに，{lit}`lake new` はプロジェクトを Git リポジトリとして初期化し，{lit}`.gitignore` ファイルを設定して中間ビルド生成物を無視します．通常，アプリケーションロジックの大部分はプログラム用のライブラリの集まりに含まれ，一方で {lit}`Main.lean` にはコマンドラインの解析や中心的なアプリケーションロジックの実行を行う小さなラッパーが含まれます．すでに存在するディレクトリにプロジェクトを作成するには，{lit}`lake init` の代わりに {lit}`lake new` を実行します．

デフォルトでは，ライブラリファイル {lit}`Greeting/Basic.lean` は1つの定義を含みます：
```file lake "first-lake/greeting/Greeting/Basic.lean" "Greeting/Basic.lean"
def hello := "world"
```

ライブラリファイル {lit}`Greeting.lean` は {lit}`Greeting/Basic.lean` をインポートします：
```file lake "first-lake/greeting/Greeting.lean" "Greeting.lean"
-- This module serves as the root of the `Greeting` library.
-- Import modules here that should be built as part of the library.
import Greeting.Basic
```

これは，{lit}`Greeting/Basic.lean` で定義された全てが {lit}`Greeting.lean` をインポートするファイルでも利用可能であることを意味します．{kw}`import` 文では，ドットはディスク上のディレクトリとして解釈されます．

実行可能なソース {lit}`Main.lean` には以下の内容が含まれています：
```file lake "first-lake/greeting/Main.lean" "Main.lean"
import Greeting

def main : IO Unit :=
  IO.println s!"Hello, {hello}!"
```

{lit}`Main.lean` は {lit}`Greeting.lean` をインポートし，{lit}`Greeting.lean` は {lit}`Greeting/Basic.lean` をインポートするので，{lit}`hello` の定義は {lit}`main` で使用可能です．

パッケージをビルドするには，{command lake "first-lake/greeting"}`lake build` を実行します．いくつかのビルドコマンドがスクロールした後，結果のバイナリは {lit}`.lake/build/bin` に置かれます． {command lake "first-lake/greeting"}`./.lake/build/bin/greeting` の実行結果は {commandOut lake}`./.lake/build/bin/greeting` です．バイナリを直接実行する代わりに、コマンド {lit}`lake exe` を使うと、必要に応じてバイナリをビルドしてから実行できます。{command lake "first-lake/greeting"}`lake exe greeting` の実行結果も {commandOut lake}`lake exe greeting` です。


# Lakefiles
%%%
tag := "lakefiles"
%%%

{lit}`lakefile.toml` は配布用の Lean コードの首尾一貫したコレクションである_パッケージ_を記述します．これは {lit}`npm` や {lit}`nuget` パッケージ，Rust のクレートと似ています．パッケージはいくつかのライブラリや実行可能ファイルを含むことができます．[Lake のドキュメント](https://lean-lang.org/doc/reference/latest/find/?domain=Verso.Genre.Manual.section&name=lake-config-toml) では、Lake の設定で利用可能なオプションについて説明されています。生成された {lit}`lakefile.toml` には以下が含まれています：
```file lake "first-lake/greeting/lakefile.toml" "lakefile.toml"
name = "greeting"
version = "0.1.0"
defaultTargets = ["greeting"]

[[lean_lib]]
name = "Greeting"

[[lean_exe]]
name = "greeting"
root = "Main"
```


生成直後の Lake 設定は3つの項目を含みます：
 * ファイルの先頭にある_パッケージ_（package）設定、
 * {lit}`Greeting` という名前の_ライブラリ_宣言
 * {lit}`greeting` という名前の_実行可能ファイル_

各 Lake 設定ファイルには、パッケージが1つだけ含まれます。一方で、依存関係・ライブラリ・実行可能ファイルはいくつでも含められます。慣例として、パッケージ名と実行可能ファイル名は小文字で始め、ライブラリは大文字で始めます。依存関係は、ほかの Lean パッケージ（ローカルまたはリモートの Git リポジトリ）の宣言です。Lake 設定ファイルの項目を使うと、ソースファイルの場所・モジュール階層・コンパイラフラグなどを設定できます。ただし、一般的にはデフォルトが妥当です。Lake 設定ファイルのうち Lean 形式で書かれたものには、さらに_外部ライブラリ_（external libraries）も含められます。外部ライブラリは Lean で書かれていないライブラリで、生成される実行可能ファイルに静的リンクされます。また、_カスタムターゲット_（custom targets）や_スクリプト_（scripts）も含められます。カスタムターゲットは、ライブラリ・実行可能ファイルの分類に自然に当てはまらないビルドターゲットです。スクリプトは基本的に {moduleName}`IO` アクション（{moduleName}`main` に似たもの）ですが、パッケージ設定のメタデータにもアクセスできます。

ライブラリ，実行可能ファイル，カスタムターゲットはすべて_ターゲット_（target）と呼ばれます．デフォルトでは，{lit}`lake build` は {lit}`defaultTargets` リストで指定されたターゲットをビルドします．デフォルトターゲットではないターゲットをビルドするには，{lit}`lake build` の後にターゲットの名前を引数として指定します．

# ライブラリとインポート
%%%
tag := "libraries-and-imports"
%%%

Lean のライブラリは名前をインポートできるソースファイルの階層的に整理されたコレクションで構成され，これを_モジュール_（moudle）と呼びます．デフォルトでは，ライブラリにはその名前と一致する1つのルートファイルがあります．今回の場合，ライブラリ {lit}`Greeting` のルートファイルは {lit}`Greeting.lean` です． {lit}`Main.lean` の最初の行 {moduleTerm}`import Greeting` は {lit}`Greeting.lean` の内容を {lit}`Main.lean` で使用可能にします．

追加のモジュールファイルをライブラリに追加するには，{lit}`Greeting` というディレクトリを作成し，その中にファイルを配置します．これらの名前はディレクトリの区切り文字をドットに置き換えることでインポートできます．例えば，以下の内容の {lit}`Greeting/Smile.lean` を作成するとします：
```file lake "second-lake/greeting/Greeting/Smile.lean" "Greeting/Smile.lean"
def Expression.happy : String := "a big smile"
```

これにより，{lit}`Main.lean` は以下のように定義を使用できます：
```file lake "second-lake/greeting/Main.lean" "Main.lean"
import Greeting
import Greeting.Smile

open Expression

def main : IO Unit :=
  IO.println s!"Hello, {hello}, with {happy}!"
```


モジュール名の階層は名前空間の階層と切り離されています．Lean では，モジュールはコード配布の単位で，名前空間はコードの集まりの単位です．つまり，{lit}`Greeting.Smile` モジュールで定義された名前は，対応する名前空間 {lit}`Greeting.Smile` に自動的に含まれるわけではありません．具体的には、{moduleName (module:=Greeting.Smile) (show:=happy)}`Expression.happy` は {lit}`Expression` 名前空間にあります。モジュールは任意の名前空間に名前を配置でき，インポートするコードはその名前空間を {kw}`open` するかどうかを選べます．{kw}`import` はソースファイルの内容を使用可能にするために使用されます．{kw}`open` は名前空間から名前をプレフィックスなしで現在のコンテキストで使用可能にします．

{moduleTerm}`open Expression` の行を書くと、{moduleName}`main` で {moduleName (module:=Greeting.Smile)}`Expression.happy` という名前に {moduleName}`happy` としてアクセスできます。名前空間は_選択的に_オープンすることもでき，特定の名前だけをプレフィックスなしで使用可能にすることができます．これは，必要な名前を括弧内に書くことで行います．例えば，{moduleTerm (module:=Aux)}`Nat.toFloat` は自然数を {moduleTerm (module:=Aux)}`Float` に変換します．これを {moduleName (module:=Aux)}`toFloat` として使用可能にするには {moduleTerm (module:=Aux)}`open Nat (toFloat)` と書きます．
