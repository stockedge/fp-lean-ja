module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "DirTree"

#doc (Manual) "IOとReaderを組み合わせる" =>
%%%
tag := "io-reader"
file := "Combining-IO-and-Reader"
%%%

リーダモナドが有用なケースの1つに、深い再帰呼び出しを通して渡されるアプリケーションの「現在の設定値」の概念があります。このようなプログラムの例は {lit}`tree` で、これはカレントディレクトリとサブディレクトリにあるファイルを再帰的に表示し、その木構造を文字で示します。この章で登場する {lit}`tree` は、北米の西海岸を彩る強大な米松（Douglas Fir）にちなんで {lit}`doug` と呼ぶことにし、ディレクトリ構造を示すときにUnicodeの罫線素片、もしくはそれに相当するASCII文字のどちらかを選べるオプションを提供します。


例として、以下のコマンドは {lit}`doug-demo` というディレクトリにディレクトリ構造といくつかの空のファイルを作成しています：
```commands doug "doug-demo"
$$ cd doug-demo
$ mkdir -p a/b/c
$ mkdir -p a/d
$ mkdir -p a/e/f
$ touch a/b/hello
$ touch a/d/another-file
$ touch a/e/still-another-file-again
```
ここで {lit}`doug` を実行すると以下の結果となります：
```commands doug "doug-demo"
$ doug
├── doug-demo/
│   ├── a/
│   │   ├── b/
│   │   │   ├── c/
│   │   │   ├── hello
│   │   ├── d/
│   │   │   ├── another-file
│   │   ├── e/
│   │   │   ├── f/
│   │   │   ├── still-another-file-again
```

# 実装
%%%
tag := "reader-io-implementation"
%%%

内部では、{lit}`doug` はディレクトリ構造を再帰的にたどりながら、設定値を下位へ渡します。この設定には2つのフィールドがあります。{anchorName Config}`useASCII` では、構造を示すために Unicode の罫線文字を使うか、ASCII の縦線とダッシュ文字を使うかを決めます。また、{anchorName Config}`currentPrefix` には、出力の各行に前置する文字列が入ります。現在のディレクトリが深くなるにつれて、ディレクトリ内にいることを示すインジケータが前置文字列に蓄積されていきます。この設定は構造体です：

```anchor Config
structure Config where
  useASCII : Bool := false
  currentPrefix : String := ""
```
この構造体は両方のフィールドにデフォルト定義を持ちます。デフォルトの {anchorName Config}`Config` はUnicodeによる表示を行い、接頭辞を付けません。

:::paragraph
{lit}`doug` の利用者はコマンドライン引数を与えられる必要があるでしょう。この使い方は以下の通りです：

```anchor usage
def usage : String :=
  "Usage: doug [--ascii]
Options:
\t--ascii\tUse ASCII characters to display the directory structure"
```
したがって、設定値はコマンドライン引数のリストを調べることで構築できます：

```anchor configFromArgs
def configFromArgs : List String → Option Config
  | [] => some {} -- both fields default
  | ["--ascii"] => some {useASCII := true}
  | _ => none
```
:::

{anchorName OldMain}`main` 関数は {anchorName OldMain}`dirTree` と呼ばれる内部ワーカーのラッパーです。この関数は設定値をもとにディレクトリの内容を表示します。{anchorName OldMain}`dirTree` を呼び出す前に、{anchorName OldMain}`main` はコマンドライン引数を処理しなければなりません。またこの関数はOSに適切な終了コードを返さなければなりません：

```anchor OldMain
def main (args : List String) : IO UInt32 := do
  match configFromArgs args with
  | some config =>
    dirTree config (← IO.currentDir)
    pure 0
  | none =>
    IO.eprintln s!"Didn't understand argument(s) {" ".separate args}\n"
    IO.eprintln usage
    pure 1
```
{anchorName OldMain}`IO.eprintln` は、標準エラーに出力する {anchorName OldShowFile}`IO.println` のバージョンです。

すべてのパスがディレクトリツリーに表示されるべきではありません。特に、{lit}`.` や {lit}`..` という名前のファイルはスキップされるべきです。これらはファイル_そのもの_というより実際にはナビゲーションのための機能であるからです。表示されるべきファイルには、通常のファイルとディレクトリの2種類があります：

```anchor Entry
inductive Entry where
  | file : String → Entry
  | dir : String → Entry
```
あるファイルを表示すべきかどうかとそのファイルの種類を決定するために、{lit}`doug` は {anchorName toEntry}`toEntry` を使用します：

```anchor toEntry
def toEntry (path : System.FilePath) : IO (Option Entry) := do
  match path.components.getLast? with
  | none => pure (some (.dir ""))
  | some "." | some ".." => pure none
  | some name =>
    pure (some (if (← path.isDir) then .dir name else .file name))
```
{anchorName names}`System.FilePath.components` はパスを、パスの区切り文字で分割した要素のリストに変換します。リストに最後の要素が無い（リストが空である）場合は、そのパスはルートディレクトリとなります。リストの最後の要素が特別なナビゲーションファイル（{lit}`.` や {lit}`..` ）である場合、このファイルは除外するべきです。それ以外の場合、ディレクトリとファイルは対応するコンストラクタでラップされます。

Leanのロジックにはディレクトリツリーが有限であることを知るすべはありません。実際に、システムによっては循環的なディレクトリ構造を構築することができます。したがって、{anchorName OldDirTree}`dirTree` は {kw}`partial` として宣言されています：

```anchor OldDirTree
partial def dirTree (cfg : Config) (path : System.FilePath) : IO Unit := do
  match ← toEntry path with
  | none => pure ()
  | some (.file name) => showFileName cfg name
  | some (.dir name) =>
    showDirName cfg name
    let contents ← path.readDir
    let newConfig := cfg.inDirectory
    doList (contents.qsort dirLT).toList fun d =>
      dirTree newConfig d.path
```
{anchorName OldDirTree}`toEntry` の呼び出しは {ref "nested-actions"}[ネストされたアクション]です。{kw}`match` のように矢印が他の意味を持ちえない位置では括弧を省略することができます。ファイル名がツリーの要素に対応していない場合（例えば {lit}`..` の場合）、{anchorName OldDirTree}`dirTree` は何もしません。ファイル名が通常のファイルを指している場合、{anchorName OldDirTree}`dirTree` は補助関数を呼び出して現在の設定値をもとにファイルを表示します。ファイル名がディレクトリを指している場合、補助関数を呼び出してディレクトリ名を表示し、その中身についてはディレクトリに入ったことを考慮して接頭辞を拡張した新しい設定のもとで再帰的に表示を行います。出力を決定的にするため、ディレクトリの内容は {anchorName compareEntries'}`dirLT` に従って比較され、ソートされます。
```anchor compareEntries'
def dirLT (e1 : IO.FS.DirEntry) (e2 : IO.FS.DirEntry) : Bool :=
  e1.fileName < e2.fileName
```

ファイルとディレクトリの名前を表示するには、{anchorName OldShowFile}`showFileName` と {anchorName OldShowFile}`showDirName` を使います：

```anchor OldShowFile
def showFileName (cfg : Config) (file : String) : IO Unit := do
  IO.println (cfg.fileName file)

def showDirName (cfg : Config) (dir : String) : IO Unit := do
  IO.println (cfg.dirName dir)
```
これらの補助関数はどちらもASCIIかUnicodeの設定を考慮する {anchorName filenames}`Config` 上の関数に委譲しています：

```anchor filenames
def Config.preFile (cfg : Config) :=
  if cfg.useASCII then "|--" else "├──"

def Config.preDir (cfg : Config) :=
  if cfg.useASCII then "|  " else "│  "

def Config.fileName (cfg : Config) (file : String) : String :=
  s!"{cfg.currentPrefix}{cfg.preFile} {file}"

def Config.dirName (cfg : Config) (dir : String) : String :=
  s!"{cfg.currentPrefix}{cfg.preFile} {dir}/"
```
同じように、{anchorName inDirectory}`Config.inDirectory` は接頭辞をディレクトリを示す印で拡張します：

```anchor inDirectory
def Config.inDirectory (cfg : Config) : Config :=
  {cfg with currentPrefix := cfg.preDir ++ " " ++ cfg.currentPrefix}
```

IOアクションをディレクトリの内容のリストに対して繰り返し実行するには、{anchorName doList}`doList` を使用します。{anchorName doList}`doList` はリスト内のすべてのアクションを実行しますが、アクションが返す値に基づいて制御の流れを決定するわけではないので {anchorName ConfigIO}`Monad` のフルパワーは必要なく、任意の {anchorName doList}`Applicative` で動作します：

```anchor doList
def doList [Applicative f] : List α → (α → f Unit) → f Unit
  | [], _ => pure ()
  | x :: xs, action =>
    action x *>
    doList xs action
```


# カスタムのモナドを使う
%%%
tag := "reader-io-custom-monad"
%%%

この実装で {lit}`doug` は動作してくれますが、手動で設定値を渡すのは冗長でエラーになりやすいです。例えば、間違った設定値が渡され、ディレクトリを掘りながら設定値が伝播してしまうことを型システムは捕捉してくれません。リーダモナドの作用によって、手動で上書きしない限り同じ設定値がすべての再帰呼び出しに渡されることが保証されます。これによってコードの冗長性が緩和されます。

{anchorName ConfigIO}`Config` についてのリーダでもある {anchorName ConfigIO}`IO` モナドを作成するには、まず {ref "custom-environments"}[評価器の例]のレシピに従って型とその {anchorName ConfigIO}`Monad` インスタンスを定義します：

```anchor ConfigIO
def ConfigIO (α : Type) : Type :=
  Config → IO α

instance : Monad ConfigIO where
  pure x := fun _ => pure x
  bind result next := fun cfg => do
    let v ← result cfg
    next v cfg
```
この {anchorName ConfigIO}`Monad` インスタンスと {anchorName Reader (module := Examples.Monads.Class)}`Reader` のインスタンスの違いは、上記のインスタンスでは {anchorName ConfigIO}`result` から返された値に直接 {anchorName ConfigIO}`next` を適用するのではなく、{anchorName ConfigIO}`bind` が返す関数のボディとして {anchorName ConfigIO}`IO` モナドの {kw}`do` 記法を使用する点です。{anchorName ConfigIO}`result` によって発生する任意の {anchorName ConfigIO}`IO` の作用は {anchorName ConfigIO}`next` が呼び出される前に発生しなければなりませんが、これは {anchorName ConfigIO}`IO` モナドの {anchorName ConfigIO}`bind` 演算子によって保証されています。{anchorName ConfigIO}`ConfigIO` は宇宙多相ではありませんが、これはベースにした {anchorName ConfigIO}`IO` 型も宇宙多相ではないからです。

{anchorName ConfigIO}`ConfigIO` アクションを実行するには設定値を与えてこのアクションを {anchorName ConfigIO}`IO` アクションに変換します：

```anchor ConfigIORun
def ConfigIO.run (action : ConfigIO α) (cfg : Config) : IO α :=
  action cfg
```
呼び出し元が直接設定値を提供すればよいため、実際にはこの関数は必要ありません。しかし、操作に名前をつけることでコードのどの部分がどのモナドで実行しようとしているかがわかりやすくなります。

次のステップは {anchorName ConfigIO}`ConfigIO` に含まれている現在の設定値にアクセスする手段を定義することです：

```anchor currentConfig
def currentConfig : ConfigIO Config :=
  fun cfg => pure cfg
```
これは {ref "custom-environments"}[評価器の例]での {anchorName Reader (module := Examples.Monads.Class)}`read` とよく似ていますが、ここでは値を返すにあたって直接ではなく {anchorName ConfigIO}`IO` の {anchorName ConfigIO}`pure` を使用しています。ディレクトリに入ると再帰呼び出しのスコープで現在の設定が変更されるため、設定を上書きする方法が必要になります：

```anchor locally
def locally (change : Config → Config) (action : ConfigIO α) : ConfigIO α :=
  fun cfg => action (change cfg)
```

{lit}`doug` で使用されるコードではほとんど設定値を必要としません。事実、{lit}`doug` は {anchorName ConfigIO}`Config` を必要としない標準ライブラリから普通の {anchorName ConfigIO}`IO` アクションを呼び出します。通常の {anchorName ConfigIO}`IO` アクションは {anchorName runIO}`runIO` を使用して実行することができ、このアクションは設定値の引数を無視します：

```anchor runIO
def runIO (action : IO α) : ConfigIO α :=
  fun _ => action
```

これらのコンポーネントを使うことで、{anchorName MedShowFileDir}`showFileName` と {anchorName MedShowFileDir}`showDirName` は {anchorName ConfigIO}`ConfigIO` モナドを通じて暗黙の設定引数を受け取るように更新することができます。設定を取得するには {ref "nested-actions"}[ネストされたアクション]を使用し、{anchorName MedShowFileDir}`IO.println` の呼び出しを実際に実行するには {anchorName runIO}`runIO` を使用します。

```anchor MedShowFileDir
def showFileName (file : String) : ConfigIO Unit := do
  runIO (IO.println ((← currentConfig).fileName file))

def showDirName (dir : String) : ConfigIO Unit := do
  runIO (IO.println ((← currentConfig).dirName dir))
```

新しい {anchorName MedDirTree}`dirTree` では {anchorName MedDirTree}`toEntry` と {anchorName MedDirTree}`readDir` の呼び出しが {anchorName runIO}`runIO` でラップされています。さらに、新しい設定を構成してプログラマが再帰呼び出しに渡す設定を追跡する代わりに、{anchorName MedDirTree}`locally` を使用して変更された設定をそれが有効な設定_でしかない_ようにプログラムの小さな領域のみに自然に限定します：

```anchor MedDirTree
partial def dirTree (path : System.FilePath) : ConfigIO Unit := do
  match ← runIO (toEntry path) with
    | none => pure ()
    | some (.file name) => showFileName name
    | some (.dir name) =>
      showDirName name
      let contents ← runIO path.readDir
      locally (·.inDirectory)
        (doList (contents.qsort dirLT).toList fun d =>
          dirTree d.path)
```

新しい {anchorName MedMain}`main` では {anchorName ConfigIORun}`ConfigIO.run` を使い、初期設定値をもとに {anchorName MedMain}`dirTree` を実行します：

```anchor MedMain
def main (args : List String) : IO UInt32 := do
    match configFromArgs args with
    | some config =>
      (dirTree (← IO.currentDir)).run config
      pure 0
    | none =>
      IO.eprintln s!"Didn't understand argument(s) {" ".separate args}\n"
      IO.eprintln usage
      pure 1
```

このカスタムのモナドは設定値を手動で渡す場合に比べて多くの利点があります：

 1. 変更が必要な場合を除き、設定が変更されずに受け渡されることを保証するのが容易
 2. 設定値を引き継ぐことと、ディレクトリの内容を表示することの関心事がより明確に分離される
 3. プログラムが巨大化するにつれて、設定値を伝播する以外は何もしない中間層がどんどん増えていく。また、設定値のロジックの変更があってもこれらのレイヤに対して修正を行う必要がない

しかし、一方で明確なマイナス面もあります：

 1. プログラムを改良し、モナドがより多くの機能を必要とするようになると、{anchorName locally}`locally` や {anchorName currentConfig}`currentConfig` などの基本的な演算子それぞれを更新する必要がある
 2. 通常の {anchorName ConfigIO}`IO` アクションを {anchorName runIO}`runIO` でラップするのは視認性が悪く、プログラムの流れを乱してしまう
 3. 手動でモナドのインスタンスを書くのは同じことの繰り返しである。リーダの作用を別のモナドに追加するテクニックは余分な文書化とコミュニケーションを要するデザインパターンである

_モナド変換子_（monad transformer）と呼ばれるテクニックを使えば、これらすべての欠点を解決することができます。モナド変換子はモナドを引数に取り、新しいモナドを返します。モナド変換子の構成は以下の通りです：
 1. このモナド変換子自体の定義、これは通常型から型への関数
 2. 内側の型がすでにモナドであると仮定する {anchorName ConfigIO}`Monad` インスタンス
 3. 内側のモナドから変換後のモナドにアクションを「持ち上げる」演算子、これは {anchorName runIO}`runIO` に似ている

# リーダを任意のモナドに付与する
%%%
tag := "ReaderT"
%%%

{anchorName ConfigIO}`ConfigIO` にてリーダの作用を {anchorName ConfigIO}`IO` に追加するのは {anchorTerm ConfigIO}`IO α` を関数型で包むことで実現しました。Leanの標準ライブラリにはこれを_どんな_多相型に対しても行うことのできる関数を備えており、{anchorName MyReaderT}`ReaderT` と呼ばれています：

```anchor MyReaderT
def ReaderT (ρ : Type u) (m : Type u → Type v) (α : Type u) :
    Type (max u v) :=
  ρ → m α
```
これの引数は以下です：
 * {anchorName MyReaderT}`ρ` はリーダから参照される環境
 * {anchorName MyReaderT}`m` は変換対象のモナドで、例えば {anchorName ConfigIO}`IO` などが入る
 * {anchorName MyReaderT}`α` はモナドの計算で返される値の型です。{anchorName MyReaderT}`α` と {anchorName MyReaderT}`ρ` のどちらも同じ宇宙に属します。というのも、このモナドで環境を引っ張ってくる演算子は {anchorTerm MyReaderTread}`m ρ` 型を持つからです。

:::paragraph
{anchorName MyReaderT}`ReaderT` を使うことで、{anchorName ConfigIO}`ConfigIO` は以下のようになります：

```anchor ReaderTConfigIO
abbrev ConfigIO (α : Type) : Type := ReaderT Config IO α
```
ここでは {kw}`abbrev` を使います。なぜなら、{anchorName ReaderTConfigIO}`ReaderT` には簡約できない定義では隠されてしまうような多くの便利な機能が標準ライブラリで定義されているからです。これらを {anchorName ConfigIO}`ConfigIO` のために直接動作させる責任を負うよりも、{anchorName ReaderTConfigIO}`ConfigIO` に {anchorTerm ReaderTConfigIO}`ReaderT Config IO` と同じ動作をさせる方が簡単です。
:::

:::paragraph
手動で書いた {anchorName currentConfig}`currentConfig` はリーダから環境を取得していました。この作用は {anchorName MyReaderTread}`ReaderT` のあらゆる用途に対して {anchorName MonadReader}`read` という名前で汎用的に定義することができます：

```anchor MyReaderTread
def read [Monad m] : ReaderT ρ m ρ :=
   fun env => pure env
```
しかし、リーダの作用を提供するすべてのモナドが {anchorName MyReaderT}`ReaderT` で構築されているわけではありません。型クラス {anchorName MonadReader}`MonadReader` を使えばどのモナドでも {anchorName MonadReader}`read` 演算子を使えるようになります：

```anchor MonadReader
class MonadReader (ρ : outParam (Type u)) (m : Type u → Type v) :
    Type (max (u + 1) v) where
  read : m ρ

instance [Monad m] : MonadReader ρ (ReaderT ρ m) where
  read := fun env => pure env

export MonadReader (read)
```
型 {anchorName MonadReader}`ρ` は出力パラメータです。なぜなら、与えられた任意のモナドは通常リーダを通して単一の型の環境しか提供しないためです。そのため、モナドがわかっている際に自動的にその型を選択することでプログラムがより書きやすくなります。
:::

{anchorName MyReaderT}`ReaderT` の {anchorName ConfigIO}`Monad` インスタンスは {anchorName ConfigIO}`ConfigIO` の {anchorName ConfigIO}`Monad` インスタンスと本質的に同じではありますが、{anchorName ConfigIO}`IO` が任意のモナド {anchorName MonadMyReaderT}`m` に置き換えられています：

```anchor MonadMyReaderT
instance [Monad m] : Monad (ReaderT ρ m) where
  pure x := fun _ => pure x
  bind result next := fun env => do
    let v ← result env
    next v env
```


次のステップは {anchorName runIO}`runIO` の使用を無くすことです。Leanはモナドの型の不一致に遭遇すると、対象のモナドに対して {anchorName MyMonadLift}`MonadLift` と呼ばれる型クラスを自動的に使用して期待されるモナドに変換しようとします。このプロセスは型強制と似ています。{anchorName MyMonadLift}`MonadLift` は以下のように定義されています：

```anchor MyMonadLift
class MonadLift (m : Type u → Type v) (n : Type u → Type w) where
  monadLift : {α : Type u} → m α → n α
```
{anchorName MyMonadLift}`monadLift` メソッドはモナド {anchorName MyMonadLift}`m` をモナド {anchorName MyMonadLift}`n` へ変換します。このプロセスは埋め込まれたモナドのアクションをその外側のモナドのアクションに変換することから「持ち上げ（lifting）」と呼ばれます。今回の場合、{anchorName ConfigIO}`IO` から {anchorTerm ReaderTConfigIO}`ReaderT Config IO` への「持ち上げ」に用いられますが、このインスタンスは_どんな_内部のモナド {anchorName MonadLiftReaderT}`m` に対して機能します：

```anchor MonadLiftReaderT
instance : MonadLift m (ReaderT ρ m) where
  monadLift action := fun _ => action
```
{anchorName MonadLiftReaderT}`monadLift` の実装は {anchorName runIO}`runIO` のそれと非常に似ています。実は、{anchorName runIO}`runIO` を使わなくても {anchorName showFileAndDir}`showFileName` と {anchorName showFileAndDir}`showDirName` を定義することができます：

```anchor showFileAndDir
def showFileName (file : String) : ConfigIO Unit := do
  IO.println s!"{(← read).currentPrefix} {file}"

def showDirName (dir : String) : ConfigIO Unit := do
  IO.println s!"{(← read).currentPrefix} {dir}/"
```

もとの {anchorName ConfigIO}`ConfigIO` から {anchorName MyReaderT}`ReaderT` を使用したバージョンに変換するにあたってまだもう一つ操作が残っています：{anchorName locally}`locally` です。この定義は {anchorName MyReaderT}`ReaderT` に直接翻訳することもできますが、Leanの標準ライブラリではより一般的なものを提供しています。標準のものは {anchorName MyMonadWithReader}`withReader` と呼ばれ、{anchorName MyMonadWithReader}`MonadWithReader` という型クラスの一部になっています：

```anchor MyMonadWithReader
class MonadWithReader (ρ : outParam (Type u)) (m : Type u → Type v) where
  withReader {α : Type u} : (ρ → ρ) → m α → m α
```
{anchorName MonadReader}`MonadReader` の同様に、環境 {anchorName MyMonadWithReader}`ρ` は {anchorName MyMonadWithReader}`outParam` です。{anchorName exportWithReader}`withReader` 操作はエクスポートされているため、前に型クラス名を書く必要はありません：

```anchor exportWithReader
export MonadWithReader (withReader)
```
{anchorName ReaderTWithReader}`ReaderT` のインスタンスは本質的には {anchorName locally}`locally` の定義と同じです：

```anchor ReaderTWithReader
instance : MonadWithReader ρ (ReaderT ρ m) where
  withReader change action :=
    fun cfg => action (change cfg)
```

以上の定義から、新しいバージョンの {anchorName readerTDirTree}`dirTree` を書くことができます：

```anchor readerTDirTree
partial def dirTree (path : System.FilePath) : ConfigIO Unit := do
  match ← toEntry path with
    | none => pure ()
    | some (.file name) => showFileName name
    | some (.dir name) =>
      showDirName name
      let contents ← path.readDir
      withReader (·.inDirectory)
        (doList (contents.qsort dirLT).toList fun d =>
          dirTree d.path)
```
{anchorName locally}`locally` を {anchorName readerTDirTree}`withReader` に置き換えた以外は、以前のものと同じです。


この節では、自前の {anchorName ConfigIO}`ConfigIO` 型を {anchorName MonadMyReaderT}`ReaderT` に置き換えても、コードの行数はそれほど減りませんでした。しかし、標準ライブラリの構成要素を使ってコードを書き直すと、長期的な利点が得られます。まず、{anchorName MyReaderT}`ReaderT` を知っている読者は、{anchorName ConfigIO}`Monad` の {anchorName ConfigIO}`ConfigIO` 用インスタンスを理解してモナド自体の意味をさかのぼるのに、時間をかける必要がありません。代わりに、自分の最初の理解に自信を持てます。次に、モナドにさらなる作用（たとえば各ディレクトリのファイル数を数えて最後に件数を表示する状態作用など）を追加する場合も、コードの変更がはるかに少なくて済みます。ライブラリが提供するモナド変換子と {anchorName MonadLiftReaderT}`MonadLift` インスタンスがうまく連携するからです。最後に、標準ライブラリに含まれる型クラスの集まりを使うと、さまざまなモナドで動作する多相コードを書けます。モナド変換子を適用した順序のような詳細を気にする必要もありません。任意のモナドで動作する関数があるのと同様に、特定の型の状態や特定の型の例外を提供する任意のモナドで動作する関数もあります。特定の具体的なモナドが状態や例外を提供する_方法_を、個別に記述する必要はありません。

# 演習問題
%%%
tag := "reader-io-exercises"
%%%

## ドットのファイルの表示の制御
%%%
tag := none
%%%

ファイル名がドット文字（{lit}`'.'`）で始まるファイルは通常、ソース管理のメタデータや設定ファイルなど、通常は隠すべきファイルを表します。{lit}`doug` にドットで始まるファイル名を表示または非表示にするオプションを追加してください。このオプションは {lit}`-a` コマンドラインオプションで制御します。

## 開始するディレクトリを引数に
%%%
tag := none
%%%

{lit}`doug` を修正してコマンドライン引数に追加で開始ディレクトリを受け取るようにしてください。
