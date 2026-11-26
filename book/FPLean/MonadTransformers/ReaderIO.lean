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

内部的には、{lit}`doug` はディレクトリ構造を再帰的に走査しながら設定値を下方に渡しています。この設定は2つのフィールドを含みます：{anchorName Config}`useASCII` はUnicodeの罫線素片とASCIIの縦棒とダッシュ文字のどちらを構造の表示に用いるかを決定し、{anchorName Config}`currentPrefix` は出力の各行の先頭につける文字列を保持します。カレントディレクトリが深くなるにつれて、そのディレクトリを接頭辞文字列に蓄積していきます。この設定値は以下の構造体です：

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
{anchorName OldMain}`IO.eprintln` is a version of {anchorName OldShowFile}`IO.println` that outputs to standard error.

Not all paths should be shown in the directory tree.
In particular, files named {lit}`.` or {lit}`..` should be skipped, as they are actually features used for navigation rather than files _per se_.
Of those files that should be shown, there are two kinds: ordinary files and directories:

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
{anchorName names}`System.FilePath.components` はパスを、パスの区切り文字で分割した要素のリストに変換します。リストに最後の要素が無い（訳注：リストが空である）場合は、そのパスはルートディレクトリとなります。リストの最後の要素が特別なナビゲーションファイル（{lit}`.` や {lit}`..` ）である場合、このファイルは除外するべきです。それ以外の場合、ディレクトリとファイルは対応するコンストラクタでラップされます。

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
The call to {anchorName OldDirTree}`toEntry` is a {ref "nested-actions"}[nested action]—the parentheses are optional in positions where the arrow couldn't have any other meaning, such as {kw}`match`.
When the filename doesn't correspond to an entry in the tree (e.g. because it is {lit}`..`), {anchorName OldDirTree}`dirTree` does nothing.
When the filename points to an ordinary file, {anchorName OldDirTree}`dirTree` calls a helper to show it with the current configuration.
When the filename points to a directory, it is shown with a helper, and then its contents are recursively shown in a new configuration in which the prefix has been extended to account for being in a new directory.
The contents of the directory are sorted in order to make the output deterministic, compared according to {anchorName compareEntries'}`dirLT`.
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

While this implementation of {lit}`doug` works, manually passing the configuration around is verbose and error-prone.
The type system will not catch it if the wrong configuration is passed downwards, for instance.
A reader effect ensures that the same configuration is passed to all recursive calls, unless it is manually overridden, and it helps make the code less verbose.

{anchorName ConfigIO}`Config` についてのリーダでもある {anchorName ConfigIO}`IO` モナドを作成するには、まず {ref "custom-environments"}[評価器の例] のレシピに従って型とその {anchorName ConfigIO}`Monad` インスタンスを定義します：

```anchor ConfigIO
def ConfigIO (α : Type) : Type :=
  Config → IO α

instance : Monad ConfigIO where
  pure x := fun _ => pure x
  bind result next := fun cfg => do
    let v ← result cfg
    next v cfg
```
The difference between this {anchorName ConfigIO}`Monad` instance and the one for {anchorName Reader (module := Examples.Monads.Class)}`Reader` is that this one uses {kw}`do`-notation in the {anchorName ConfigIO}`IO` monad as the body of the function that {anchorName ConfigIO}`bind` returns, rather than applying {anchorName ConfigIO}`next` directly to the value returned from {anchorName ConfigIO}`result`.
Any {anchorName ConfigIO}`IO` effects performed by {anchorName ConfigIO}`result` must occur before {anchorName ConfigIO}`next` is invoked, which is ensured by the {anchorName ConfigIO}`IO` monad's {anchorName ConfigIO}`bind` operator.
{anchorName ConfigIO}`ConfigIO` is not universe polymorphic because the underlying {anchorName ConfigIO}`IO` type is also not universe polymorphic.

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
これは {ref "custom-environments"}[評価器の例] での {anchorName Reader (module := Examples.Monads.Class)}`read` とよく似ていますが、ここでは値を返すにあたって直接ではなく {anchorName ConfigIO}`IO` の {anchorName ConfigIO}`pure` を使用しています。ディレクトリに入ると再帰呼び出しのスコープで現在の設定が変更されるため、設定を上書きする方法が必要になります：

```anchor locally
def locally (change : Config → Config) (action : ConfigIO α) : ConfigIO α :=
  fun cfg => action (change cfg)
```

{lit}`doug` で使用されるコードではほとんど設定値を必要としません。事実、{lit}`doug` は {anchorName ConfigIO}`Config` を必要としない標準ライブラリから普通の {anchorName ConfigIO}`IO` アクションを呼び出します。通常の {anchorName ConfigIO}`IO` アクションは {anchorName runIO}`runIO` を使用して実行することができ、このアクションは設定値の引数を無視します：

```anchor runIO
def runIO (action : IO α) : ConfigIO α :=
  fun _ => action
```

これらのコンポーネントを使うことで、{anchorName MedShowFileDir}`showFileName` と {anchorName MedShowFileDir}`showDirName` は {anchorName ConfigIO}`ConfigIO` モナドを通じて暗黙の設定引数を受け取るように更新することができます。設定を取得するには {ref "nested-actions"}[ネストされたアクション] を使用し、{anchorName MedShowFileDir}`IO.println` の呼び出しを実際に実行するには {anchorName runIO}`runIO` を使用します。

```anchor MedShowFileDir
def showFileName (file : String) : ConfigIO Unit := do
  runIO (IO.println ((← currentConfig).fileName file))

def showDirName (dir : String) : ConfigIO Unit := do
  runIO (IO.println ((← currentConfig).dirName dir))
```

In the new version of {anchorName MedDirTree}`dirTree`, the calls to {anchorName MedDirTree}`toEntry` and {anchorName MedDirTree}`readDir` are wrapped in {anchorName runIO}`runIO`.
Additionally, instead of building a new configuration and then requiring the programmer to keep track of which one to pass to recursive calls, it uses {anchorName MedDirTree}`locally` to naturally delimit the modified configuration to only a small region of the program, in which it is the _only_ valid configuration:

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

 1. It is easier to ensure that configurations are passed down unchanged, except when changes are desired
 2. The concern of passing the configuration onwards is more clearly separated from the concern of printing directory contents
 3. As the program grows, there will be more and more intermediate layers that do nothing with configurations except propagate them, and these layers don't need to be rewritten as the configuration logic changes

しかし、一方で明確なマイナス面もあります：

 1. As the program evolves and the monad requires more features, each of the basic operators such as {anchorName locally}`locally` and {anchorName currentConfig}`currentConfig` will need to be updated
 2. Wrapping ordinary {anchorName ConfigIO}`IO` actions in {anchorName runIO}`runIO` is noisy and distracts from the flow of the program
 3. Writing monads instances by hand is repetitive, and the technique for adding a reader effect to another monad is a design pattern that requires documentation and communication overhead

_モナド変換子_（monad transformer）と呼ばれるテクニックを使えば、これらすべての欠点を解決することができます。モナド変換子はモナドを引数に取り、新しいモナドを返します。モナド変換子の構成は以下の通りです：
 1. A definition of the transformer itself, which is typically a function from types to types
 2. A {anchorName ConfigIO}`Monad` instance that assumes the inner type is already a monad
 3. An operator to “lift” an action from the inner monad to the transformed monad, akin to {anchorName runIO}`runIO`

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
 * {anchorName MyReaderT}`ρ` is the environment that is accessible to the reader
 * {anchorName MyReaderT}`m` is the monad that is being transformed, such as {anchorName ConfigIO}`IO`
 * {anchorName MyReaderT}`α` is the type of values being returned by the monadic computation
Both {anchorName MyReaderT}`α` and {anchorName MyReaderT}`ρ` are in the same universe because the operator that retrieves the environment in the monad will have type {anchorTerm MyReaderTread}`m ρ`.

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
The type {anchorName MonadReader}`ρ` is an output parameter because any given monad typically only provides a single type of environment through a reader, so automatically selecting it when the monad is known makes programs more convenient to write.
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
{anchorName MyMonadLift}`monadLift` メソッドはモナド {anchorName MyMonadLift}`m` をモナド {anchorName MyMonadLift}`n` へ変換します。このプロセスは埋め込まれたモナドのアクションをその外側のモナドのアクションに変換することから「持ち上げ（lifting）」と呼ばれます。今回の場合、{anchorName ConfigIO}`IO` から　{anchorTerm ReaderTConfigIO}`ReaderT Config IO` への「持ち上げ」に用いられますが、このインスタンスは_どんな_内部のモナド {anchorName MonadLiftReaderT}`m` に対して機能します：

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


Replacing the custom {anchorName ConfigIO}`ConfigIO` type with {anchorName MonadMyReaderT}`ReaderT` did not save a large number of lines of code in this section.
However, rewriting the code using components from the standard library does have long-term benefits.
First, readers who know about {anchorName MyReaderT}`ReaderT` don't need to take time to understand the {anchorName ConfigIO}`Monad` instance for {anchorName ConfigIO}`ConfigIO`, working backwards to the meaning of monad itself.
Instead, they can be confident in their initial understanding.
Next, adding further effects to the monad (such as a state effect to count the files in each directory and display a count at the end) requires far fewer changes to the code, because the monad transformers and {anchorName MonadLiftReaderT}`MonadLift` instances provided in the library work well together.
Finally, using a set of type classes included in the standard library, polymorphic code can be written in such a way that it can work with a variety of monads without having to care about details like the order in which the monad transformers were applied.
Just as some functions work in any monad, others can work in any monad that provides a certain type of state, or a certain type of exceptions, without having to specifically describe the _way_ in which a particular concrete monad provides the state or exceptions.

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
