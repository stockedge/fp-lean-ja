module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.MonadTransformers.Do"


#doc (Manual) "More do Features" =>
%%%
tag := "more-do-features"
file := "More-do-Features"
%%%

Leanの {kw}`do` 記法はモナドを使ったプログラムを書くにあたって命令型プログラミング言語と同じように書くための構文を提供しています。{kw}`do` 記法はモナドを使ったプログラムのための構文を提供するだけでなく、ある種のモナド変換子を使うための構文を提供しています。

# 分岐1つの {kw}`if`
%%%
tag := "single-branched-if"
%%%

モナドを扱うときによくあるパターンはある条件が真である場合にのみ副作用を実行することです。例えば、{anchorName countLettersModify (module := Examples.MonadTransformers.Defs)}`countLetters` は母音か子音かのチェックを含んでおり、どちらでもない文字は状態に影響を与えません。これは {kw}`else` ブランチが {anchorTerm countLettersModify (module := Examples.MonadTransformers.Defs)}`pure ()` に評価されることで捕捉されます：

```anchor countLettersModify (module := Examples.MonadTransformers.Defs)
def countLetters (str : String) : StateT LetterCounts (Except Err) Unit :=
  let rec loop (chars : List Char) := do
    match chars with
    | [] => pure ()
    | c :: cs =>
      if c.isAlpha then
        if vowels.contains c then
          modify fun st => {st with vowels := st.vowels + 1}
        else if consonants.contains c then
          modify fun st => {st with consonants := st.consonants + 1}
        else -- modified or non-English letter
          pure ()
      else throw (.notALetter c)
      loop cs
  loop str.toList
```

{kw}`if` が式ではなく、{kw}`do` ブロック内の文である場合、{anchorTerm countLettersModify (module:=Examples.MonadTransformers.Defs)}`else pure ()` は単に省略することができ、Leanは自動的に補完します。以下の {anchorName countLettersNoElse}`countLetters` の定義は完全に等価です：

```anchor countLettersNoElse
def countLetters (str : String) : StateT LetterCounts (Except Err) Unit :=
  let rec loop (chars : List Char) := do
    match chars with
    | [] => pure ()
    | c :: cs =>
      if c.isAlpha then
        if vowels.contains c then
          modify fun st => {st with vowels := st.vowels + 1}
        else if consonants.contains c then
          modify fun st => {st with consonants := st.consonants + 1}
      else throw (.notALetter c)
      loop cs
  loop str.toList
```
状態モナドを使ってあるモナド的なチェックを満たすリストの項目を数えるプログラムは次のように書くことができます：

```anchor count
def count [Monad m] [MonadState Nat m] (p : α → m Bool) : List α → m Unit
  | [] => pure ()
  | x :: xs => do
    if ← p x then
      modify (· + 1)
    count p xs
```

同様に、{lit}`if not E1 then STMT...` は代わりに {lit}`unless E1 do STMT...` と書くことができます。モナドチェックを満たさない要素をカウントする {anchorName count}`count` の逆は {kw}`if` を {kw}`unless` に置き換えて書くことができます：

```anchor countNot
def countNot [Monad m] [MonadState Nat m] (p : α → m Bool) : List α → m Unit
  | [] => pure ()
  | x :: xs => do
    unless ← p x do
      modify (· + 1)
    countNot p xs
```

分岐1つの {kw}`if` と {kw}`unless` を理解するのに、モナド変換子について考える必要はありません。これらは単に足りない分岐を {anchorTerm count}`pure ()` に置き換えるだけです。しかし本節の残りで紹介する拡張機能は、Leanが {kw}`do` ブロックを自動的に書き換えて、{kw}`do` ブロックが書かれているモナドの上にローカルな変換子を追加する必要があります。

# 早期リターン
%%%
tag := "early-return"
%%%

標準ライブラリにはあるチェックを満たすリストの最初の要素を返す {anchorName findHuh}`List.find?` という関数があります。{anchorName findHuh}`Option` がモナドであることを利用しないシンプルな実装では、再帰関数を使ってリスト上をループし、お望みの要素のところで {kw}`if` でループを止めます。

```anchor findHuhSimple
def List.find? (p : α → Bool) : List α → Option α
  | [] => none
  | x :: xs =>
    if p x then
      some x
    else
      find? p xs
```

命令型言語では関数の実行を中断するのに通常 {kw}`return` キーワードを用いて呼び出し元に値を返します。Leanでは、これを {kw}`do` 記法で使用することができます。{kw}`return` は {kw}`do` ブロックの実行を停止し、{kw}`return` に渡された引数をそのモナドから返される値とします。つまり、{anchorName findHuhFancy}`List.find?` は以下のように書くことができます。

```anchor findHuhFancy
def List.find? (p : α → Bool) : List α → Option α
  | [] => failure
  | x :: xs => do
    if p x then return x
    find? p xs
```

命令型言語の早期リターンは現在のスタックフレームを巻き戻すだけの例外に似ています。早期リターンと例外はどちらもコードブロックの実行を終了し、そのコードの結果を投げられた例外の値で効率的に置き換えます。裏側では、Leanにおいての早期リターンは {anchorName runCatch}`ExceptT` を用いて実装されています。早期リターンを用いる各 {kw}`do` ブロックは例外ハンドラ（関数 {anchorName MonadExcept (module:=Examples.MonadTransformers.Defs)}`tryCatch` において用いられる意味）でラップされています。早期リターンは例外として値を投げることに変換され、ハンドラは投げられた値をキャッチしてそのまま返します。言い換えると、{kw}`do` ブロックの元の戻り値の型は例外の型としても使われます。

これをより具体的にすると、補助関数 {anchorName runCatch}`runCatch` は例外の型と戻り値の型が同じ時にモナド変換子のスタックの一番上から {anchorName runCatch}`ExceptT` の層を取り除きます：

```anchor runCatch
def runCatch [Monad m] (action : ExceptT α m α) : m α := do
  match ← action with
  | Except.ok x => pure x
  | Except.error x => pure x
```
{anchorName findHuh}`List.find?` を {kw}`do` ブロックで早期リターンを使用する実装から使用しない実装に変換するには、{kw}`do` ブロックを {anchorName desugaredFindHuh}`runCatch` で包み、早期リターンを {anchorName desugaredFindHuh}`throw` に置き換えます：

```anchor desugaredFindHuh
def List.find? (p : α → Bool) : List α → Option α
  | [] => failure
  | x :: xs =>
    runCatch do
      if p x then throw x else pure ()
      monadLift (find? p xs)
```

早期リターンを用いた方が良い別のシチュエーションとして、引数や入力が正しくない場合に早期に終了するコマンドラインアプリがあります。多くのプログラムでは、プログラム本体に進む前に引数や入力を検証するセクションから始まります。次のバージョンの {ref "running-a-program"}[挨拶プログラム {lit}`hello-name`] はコマンドライン引数が与えられていないことをチェックします：
```anchor main (module := EarlyReturn)
def main (argv : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr

  unless argv == [] do
    stderr.putStrLn s!"Expected no arguments, but got {argv.length}"
    return 1

  stdout.putStrLn "How would you like to be addressed?"
  stdout.flush

  let name := (← stdin.getLine).trimAscii
  if name.isEmpty then
    stderr.putStrLn s!"No name provided"
    return 1

  stdout.putStrLn s!"Hello, {name}!"

  return 0
```
これを引数無しで実行し、{lit}`David` という名前を入力すると以前のものと同じ結果になります：
```interaction «early-return» "early-return"
{ command := "lean", args := #["--run", "EarlyReturn.lean"],
  script := #[
    .expect "How would you like to be addressed?",
    .send "David",
    .expect "Hello, David!",
    .exitCode 0] }
---
$ lean --run EarlyReturn.lean
< How would you like to be addressed?
> David
< Hello, David!
```

しかし入力待ちへの回答の代わりにコマンドライン引数として名前を指定するとエラーになります：
```interaction «early-return» "early-return"
{ command := "lean", args := #["--run", "EarlyReturn.lean", "David"],
  script := #[
    .expect "Expected no arguments, but got 1",
    .exitCode 1] }
---
$ lean --run EarlyReturn.lean David
< Expected no arguments, but got 1
```

そして名前を入力しない場合は別のエラーになります：
```interaction «early-return» "early-return"
{ command := "lean", args := #["--run", "EarlyReturn.lean"],
  script := #[
    .expect "How would you like to be addressed?",
    .send "",
    .expect "No name provided",
    .exitCode 1] }
---
$ lean --run EarlyReturn.lean
< How would you like to be addressed?
>
< No name provided
```

上記で見たように早期リターンを使うプログラムでは制御の流れをネストする必要が無くなりますが、これを早期リターンを使わないように実装すると以下のようになります：
```anchor nestedmain (module := EarlyReturn)
def main (argv : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr

  if argv != [] then
    stderr.putStrLn s!"Expected no arguments, but got {argv.length}"
    pure 1
  else
    stdout.putStrLn "How would you like to be addressed?"
    stdout.flush

    let name := (← stdin.getLine).trimAscii
    if name.isEmpty then
      stderr.putStrLn s!"No name provided"
      pure 1
    else
      stdout.putStrLn s!"Hello, {name}!"
      pure 0
```

早期リターンについてLeanと命令型言語でのそれの大きな違いは、Leanの早期リターンは現在の {kw}`do` ブロックのみに適用されるという点です。関数の定義全体が1つの同じ {kw}`do` ブロック内にある場合、この違いは問題になりません。しかし、{kw}`do` が他の構造体の中にある場合はその違いが明らかになります。例えば、{anchorName greet}`greet` の以下の定義について：

```anchor greet
def greet (name : String) : String :=
  "Hello, " ++ Id.run do return name
```
the expression {anchorTerm greetDavid}`greet "David"` evaluates to {anchorTerm greetDavid}`"Hello, David"`, not just {anchorTerm greetDavid}`"David"`.

# 繰り返し処理
%%%
tag := "loops"
%%%

可変状態を扱うような全てのプログラムが状態を引数として受け取るプログラムとして書けるように、すべての繰り返しは再帰関数として書くことができます。その観点で言えば、{anchorName findHuh}`List.find?` はまさに再帰関数として見ることができます。結論から言うと、その場合の定義はリストの構造を反映したものになっています：もし先頭がチェックを通過すればその要素が返されます；さもなくば後続のリストを見に行きます。もしリストに要素が1つも無ければ、結果は {anchorName findHuhSimple}`none` になります。一方で見方を変えれば、{anchorName findHuh}`List.find?` は繰り返し処理の関数として見ることができます。この関数はとどのつまり、チェックを満たすものが見つかるまで順番に要素を調べ、見つかった時点で終了するものだからです。ループが戻らずに終了した場合、結果は {anchorName findHuhSimple}`none` になります。

## Looping with ForM
%%%
tag := "looping-with-forM"
%%%

Lean includes a type class that describes looping over a container type.
This class is called {anchorName ForM}`ForM`:

```anchor ForM
class ForM (m : Type u → Type v) (γ : Type w₁)
    (α : outParam (Type w₂)) where
  forM (coll : γ) (f : α → m PUnit) : m PUnit
```
This class is quite general.
The parameter {anchorName ForM}`m` allows some desired effects and is typically a monad, {anchorName ForM}`γ` is the collection to be looped over, and {anchorName ForM}`α` is the type of elements from the collection.
Usually, {anchorName ForM}`m` is allowed to be any monad, but it is possible to have a data structure that e.g. only supports looping in {anchorName printArray}`IO`.
The method {anchorName ForM}`forM` takes a collection and an action to be run for its effects on each element from the collection, and is then responsible for running the actions.

このクラスの {anchorName ListForM}`List` に対するインスタンスは {anchorName ListForM}`m` としてどんなモナドでも取ることができます。{anchorName ForM}`γ` には {anchorTerm ListForM}`List α` を、クラスの {anchorName ForM}`α` にはリストに渡しているものと同じ {anchorName ListForM}`α` を設定します：

```anchor ListForM
def List.forM [Monad m] : List α → (α → m PUnit) → m PUnit
  | [], _ => pure ()
  | x :: xs, action => do
    action x
    forM xs action

instance [Monad m] : ForM m (List α) α where
  forM := List.forM
```
The {ref "reader-io-implementation"}[function {anchorName doList (module := DirTree)}`doList` from {lit}`doug`] is {anchorName ForM}`forM` for lists.
{anchorName ForM}`forM` can be used to make {anchorName countLettersForM}`countLetters` much shorter:

```anchor countLettersForM
def countLetters (str : String) : StateT LetterCounts (Except Err) Unit :=
  forM str.toList fun c => do
    if c.isAlpha then
      if vowels.contains c then
        modify fun st => {st with vowels := st.vowels + 1}
      else if consonants.contains c then
        modify fun st => {st with consonants := st.consonants + 1}
    else throw (.notALetter c)
```


これの {anchorName ManyForM}`Many` に対するインスタンスも同じようなものになります：

```anchor ManyForM
def Many.forM [Monad m] : Many α → (α → m PUnit) → m PUnit
  | Many.none, _ => pure ()
  | Many.more first rest, action => do
    action first
    forM (rest ()) action

instance [Monad m] : ForM m (Many α) α where
  forM := Many.forM
```

{anchorName ForM}`γ` はどんな型でもよいため、{anchorName ForM}`ForM` は多相的ではないコレクションもサポートしています。非常に単純なコレクションとして、与えられた数より小さい自然数を降順に並べたものを考えます：

```anchor AllLessThan
structure AllLessThan where
  num : Nat
```
Its {anchorName ForM}`ForM` operator applies the provided action to each smaller {anchorName ListCount}`Nat`:

```anchor AllLessThanForM
def AllLessThan.forM [Monad m]
    (coll : AllLessThan) (action : Nat → m Unit) :
    m Unit :=
  let rec countdown : Nat → m Unit
    | 0 => pure ()
    | n + 1 => do
      action n
      countdown n
  countdown coll.num

instance [Monad m] : ForM m AllLessThan Nat where
  forM := AllLessThan.forM
```
Running {anchorName AllLessThanForMRun}`IO.println` on each number less than five can be accomplished with {anchorName ForM}`ForM`:
```anchor AllLessThanForMRun
#eval forM { num := 5 : AllLessThan } IO.println
```
```anchorInfo AllLessThanForMRun
4
3
2
1
0
```

特定のモナドでのみ動作する {anchorName ForM}`ForM` インスタンスの例として、標準入力のようなIOストリームから読み込まれた行に対してループするものがあります：
```anchor LinesOf (module := ForMIO)
structure LinesOf where
  stream : IO.FS.Stream

partial def LinesOf.forM
    (readFrom : LinesOf) (action : String → IO Unit) :
    IO Unit := do
  let line ← readFrom.stream.getLine
  if line == "" then return ()
  action line
  forM readFrom action

instance : ForM IO LinesOf String where
  forM := LinesOf.forM
```
The definition of {anchorName LinesOf (module := ForMIO)}`LinesOf.forM` is marked {kw}`partial` because there is no guarantee that the stream is finite.
In this case, {anchorName names}`IO.FS.Stream.getLine` works only in the {anchorName countToThree}`IO` monad, so no other monad can be used for looping.

次のサンプルプログラムではこの繰り返し構造を使って、文字を含まない行をフィルタリングします：
```anchor main (module := ForMIO)
def main (argv : List String) : IO UInt32 := do
  if argv != [] then
    IO.eprintln "Unexpected arguments"
    return 1

  forM (LinesOf.mk (← IO.getStdin)) fun line => do
    if line.any (·.isAlpha) then
      IO.print line

  return 0
```
```commands formio "formio" (show := false)
$ ls
expected
test-data
$ cp ../ForMIO.lean .
$ ls
ForMIO.lean
expected
test-data
```
{lit}`test-data` ファイルの中身が以下の場合：
```file formio "formio/test-data"
Hello!
!!!!!
12345
abc123

Ok
```
{lit}`ForMIO.lean` に格納されているこのプログラムを実行すると次のような出力が得られます：
```commands formio "formio"
$ lean --run ForMIO.lean < test-data
Hello!
abc123
Ok
```

## 繰り返し処理の停止
%%%
tag := "break"
%%%

Terminating a loop early is difficult to do with {anchorName ForM}`ForM`.
Writing a function that iterates over the {anchorName AllLessThan}`Nat`s in an {anchorName AllLessThan}`AllLessThan` only until {anchorTerm OptionTcountToThree}`3` is reached requires a means of stopping the loop partway through.
One way to achieve this is to use {anchorName ForM}`ForM` with the {anchorName OptionTExec}`OptionT` monad transformer.
The first step is to define {anchorName OptionTExec}`OptionT.exec`, which discards information about both the return value and whether or not the transformed computation succeeded:

```anchor OptionTExec
def OptionT.exec [Applicative m] (action : OptionT m α) : m Unit :=
  action *> pure ()
```
そして {anchorName OptionTExec}`OptionT` の {anchorName AlternativeOptionT (module:=Examples.MonadTransformers.Defs)}`Alternative` インスタンスで失敗させるようにすることで、繰り返し処理を早期に終了させることができます：

```anchor OptionTcountToThree
def countToThree (n : Nat) : IO Unit :=
  let nums : AllLessThan := ⟨n⟩
  OptionT.exec (forM nums fun i => do
    if i < 3 then failure else IO.println i)
```
以下の簡易的なテストで、この解決策が機能することが確認できます：
```anchor optionTCountSeven
#eval countToThree 7
```
```anchorInfo optionTCountSeven
6
5
4
3
```

しかし、このコードはあまり読みやすくありません。繰り返し処理を早期に終了することは一般的なタスクであることから、Leanはこれを容易に実現できるよう追加の糖衣構文を用意しています。上記の関数は以下のようにも書けます：

```anchor countToThree
def countToThree (n : Nat) : IO Unit := do
  let nums : AllLessThan := ⟨n⟩
  for i in nums do
    if i < 3 then break
    IO.println i
```
試しに動かしてみると前のものと同じように動作することがはっきりするでしょう：
```anchor countSevenFor
#eval countToThree 7
```
```anchorInfo countSevenFor
6
5
4
3
```

:::paragraph
The {kw}`for`{lit}` ...`{kw}`in`{lit}` ...`{kw}`do`{lit}` ...` syntax desugars to the use of a type class called {anchorName ForInIOAllLessThan}`ForIn`, which is a somewhat more complicated version of {anchorName ForM}`ForM` that keeps track of state and early termination.
The standard library provides an adapter that converts a {anchorName ForM}`ForM` instance into a {anchorName ForInIOAllLessThan}`ForIn` instance, called {anchorName ForInIOAllLessThan}`ForM.forIn`.
This adapter uses {anchorName countLettersForM}`StateT` and {anchorName runCatch}`ExceptT` internally, so it requires that the {anchorName ForM}`ForM` instance can be used with monads built from monad transformers, rather than just one specific monad.
To enable {kw}`for` loops based on a {anchorName ForM}`ForM` instance, add something like the following, with appropriate replacements for {anchorName AllLessThan}`AllLessThan` and {anchorName AllLessThan}`Nat`:
```anchor ForInIOAllLessThan
instance [Monad m] : ForIn m AllLessThan Nat where
  forIn := ForM.forIn
```
:::

Early return is supported in {kw}`for` loops.
The translation of {kw}`do` blocks with early return into a use of an exception monad transformer applies equally well underneath {anchorName ForM}`ForM` as the earlier use of {anchorName OptionTExec}`OptionT` to halt iteration does.
This version of {anchorName findHuh}`List.find?` makes use of both:

```anchor findHuh
def List.find? (p : α → Bool) (xs : List α) : Option α := do
  for x in xs do
    if p x then return x
  failure
```

{kw}`break` に加え、{kw}`for` ループは繰り返し内でループ本体の残りをスキップするための {kw}`continue` をサポートしています。上記とは別の（しかしわかりづらい） {anchorName findHuhCont}`List.find?` の形式化はチェックを満たさない要素をスキップします：

```anchor findHuhCont
def List.find? (p : α → Bool) (xs : List α) : Option α := do
  for x in xs do
    if not (p x) then continue
    return x
  failure
```

A {deftech}_range_ represents a series of consecutive elements of some type, from a lower bound to an upper bound.
The bounds may be _open_, in which case the bound is not included in the range, or _closed_, in which case the bound is included in the range.
Ranges may also be unbounded, continuing either infinitely or until they reach the least or greatest value in the type.

:::paragraph
Ranges are represented by a collection of types with a naming convention that describes their bounds.
Each type's name begins with {lit}`R`, and the next two letters determine the lower and upper bounds, respectively:

* {lit}`o` represents an open bound, where the bound value is not included.
* {lit}`c` represents a closed bound, where the bound value is included.
* {lit}`i` represents an infinite bound that does not restrict its range.

For example, the type {anchorTerm names}`Std.Rco Nat` represents left-closed right-open sequences of {anchorName names}`Nat`s that include their lower bound but omit their upper bound, and {anchorTerm names}`Std.Roi Nat` represents infinite sequences of {anchorName names}`Nat`s that begin just above their lower bound.
Infinite bounds do not always result in infinite ranges; for example, even though a {anchorTerm names}`Std.Rio Nat` has no lower bound, the sequence is finite because {anchorName names}`Nat` itself has an inherent lower bound of {anchorTerm names}`0`.
:::

Lean has special syntax to construct ranges, in which each bound can be specified.
A range is specified by placing three dots between its bounds, which may themselves be specified as either specific values or asterisks for unbounded ranges.
For example, the range from {anchorTerm ranges}`3` to {anchorTerm ranges}`10` is written {anchorTerm ranges}`3...10` and has type {anchorTerm ranges}`Std.Rco Nat`.
By default, ranges are left-closed right-open.
This means that {anchorTerm ranges}`3...10` includes {anchorTerm ranges}`3` but does not include {anchorTerm ranges}`10`.
These defaults can be overridden: {lit}`<` can be used to specify an open upper or lower bound, and {lit}`=` can be used to specify a closed upper bound.
{anchorTerm ranges}`3<...=10` does not include {anchorTerm ranges}`3`, but it does include {anchorTerm ranges}`10`, while {anchorTerm ranges}`3...=10` includes both and {anchorTerm ranges}`3<...10` includes neither.
{anchorTerm ranges}`3<...=10` has type {anchorTerm ranges}`Std.Roc Nat`, and {anchorTerm ranges}`3<...10` has type {anchorTerm ranges}`Std.Roo Nat`.
The range {anchorTerm ranges}`*...5` contains the numbers {anchorTerm ranges}`0`, {anchorTerm ranges}`1`, {anchorTerm ranges}`2`, {anchorTerm ranges}`3`, and {anchorTerm ranges}`4`, while {anchorTerm ranges}`3...*` contains all natural numbers that are greater than or equal to {anchorTerm ranges}`3`.

Ranges are always in ascending order.
If the lower bound of a range is greater than its upper bound, then it includes no values, rather than proceeding in reverse order.
For example, {anchorTerm ranges}`10...3` is empty.

:::paragraph
Ranges can be used with {kw}`for` loops to draw values from the range when instances for the appropriate type classes exist.
This program prints the even numbers from four to eight:
```anchor fourToEight
def fourToEight : IO Unit := do
  for i in 2...5 do
    IO.println (i * 2)
```
実行すると次を得ます：
```anchorInfo fourToEightOut
4
6
8
```
This displays the letters from {anchorTerm showLetters}`'l'` to {anchorTerm showLetters}`'p'`:
```anchor showLetters
#eval do
  for letter in 'l'...='p' do
    IO.println letter
```
```anchorInfo showLetters
l
m
n
o
p
```
:::


最後に、{kw}`for` ループは {kw}`in` 節をカンマで区切ることで複数のコレクションを並列に繰り返し処理することができます。繰り返しは最初のコレクションの要素がなくなると停止するので、次の宣言：

```anchor parallelLoop
def parallelLoop := do
  for x in ["currant", "gooseberry", "rowan"], y in 'a'...'e' do
    IO.println (x, y)
```
は以下の3行を出力します：
```anchor parallelLoopOut
#eval parallelLoop
```
```anchorInfo parallelLoopOut
(currant, a)
(gooseberry, b)
(rowan, c)
```

Many data structures implement an enhanced version of the {anchorName ForInIOAllLessThan}`ForIn` type class that adds evidence that the element was drawn from the collection to the loop body.
These can be used by providing a name for the evidence prior to the name of the element.
This function prints all the elements of an array together with their indices, and the compiler is able to determine that the array lookups are all safe due to the evidence {anchorName printArray}`h`:

```anchor printArray
def printArray [ToString α] (xs : Array α) : IO Unit := do
  for h : i in 0...xs.size do
    IO.println s!"{i}:\t{xs[i]}"
```
In this example, {anchorName printArray}`h` is evidence that {anchorTerm printArrayEv}`i ∈ 0...xs.size`, and the tactic that checks whether {anchorTerm printArrayEv}`xs[i]` is safe is able to transform this into evidence that {anchorTerm printArrayEv}`i < xs.size`.

# 可変変数
%%%
tag := "let-mut"
%%%

In addition to early {kw}`return`, {kw}`else`-less {kw}`if`, and {kw}`for` loops, Lean supports local mutable variables within a {kw}`do` block.
Behind the scenes, these mutable variables desugar to code that's equivalent to {anchorName twoStateT}`StateT`, rather than being implemented by true mutable variables.
Once again, functional programming is used to simulate imperative programming.

局所可変変数はただの {kw}`let` の代わりに {kw}`let mut` で導入します。以下の定義 {anchorName two}`two` は恒等モナド {anchorName sameBlock}`Id` を使って作用を持ち込まない {kw}`do` 記法を利用しており、{anchorTerm two_spec}`2` になります：

```anchor two
def two : Nat := Id.run do
  let mut x := 0
  x := x + 1
  x := x + 1
  return x
```
このコードは {anchorName twoStateT}`StateT` を使って {anchorTerm twoStateT}`1` を2回加算する定義と同じです：

```anchor twoStateT
def two : Nat :=
  let block : StateT Nat Id Nat := do
    modify (· + 1)
    modify (· + 1)
    return (← get)
  let (result, _finalState) := block 0
  result
```

局所可変変数はモナド変換子のための便利な記法を提供する {kw}`do` 記法の他の全ての機能とうまく連動します。定義 {anchorName three}`three` は要素数が3つの数値リストの数を数えます：

```anchor three
def three : Nat := Id.run do
  let mut x := 0
  for _ in [1, 2, 3] do
    x := x + 1
  return x
```
同じように、{anchorName six}`six` はリストの要素を足し合わせます：

```anchor six
def six : Nat := Id.run do
  let mut x := 0
  for y in [1, 2, 3] do
    x := x + y
  return x
```

{anchorName ListCount}`List.count` はリスト内で何らかのチェックを満たす要素の数を数えます：

```anchor ListCount
def List.count (p : α → Bool) (xs : List α) : Nat := Id.run do
  let mut found := 0
  for x in xs do
    if p x then found := found + 1
  return found
```

局所可変変数は明示的にローカルで {anchorName twoStateT}`StateT` を使用するよりも使いやすく、読みやすくなります。しかし、命令型言語での無制限な可変変数のような完全な力は持っていません。特に、これらは導入された {kw}`do` ブロックの中でしか変更できません。これは、例えば {kw}`for` ループを同じ機能を持つ再帰的な補助関数に置き換えることができないことを意味します。このバージョンの {anchorName nonLocalMut}`List.count` ：
```anchor nonLocalMut
def List.count (p : α → Bool) (xs : List α) : Nat := Id.run do
  let mut found := 0
  let rec go : List α → Id Unit
    | [] => pure ()
    | y :: ys => do
      if p y then found := found + 1
      go ys
  return found
```
は {anchorName nonLocalMut}`found` を更新しようとした時に次のようなエラーを出します：
```anchorError nonLocalMut
Variable `found` cannot be mutated. Only variables declared using `let mut` can be mutated.
      If you did not intend to mutate but define `found`, consider using `let found` instead
```
これは再帰関数が恒等モナドで記述され、変数が導入された {kw}`do` ブロックのモナドだけが {anchorName twoStateT}`StateT` で変換されるからです。

# どこまでを {kw}`do` ブロックとみなすか？
%%%
tag := "do-block-boundaries"
%%%

{kw}`do` 記法の多くの機能は1つの {kw}`do` ブロックにのみ適用されます。早期リターンは現在のブロックを終了させ、可変変数はそれが定義されたブロックの中でしか可変にできません。これらを効果的に使うには、何をもって「同じブロック」であるのかを知ることが重要です。

一般的に言って、{kw}`do` キーワードにつづくインデントされたブロックはブロックとみなされ、その内部にある一連の文はブロックの一部となります。しかし、ブロックに含まれている独立したブロックの文は、含まれているにもかかわらず外側のブロックの一部とはみなされません。ただし、実際に何を同じブロックとみなすかはやや曖昧であるため、いくつかの例を挙げておきましょう。ルールの性質は可変変数を持つプログラムを用意し、どこで変数の更新が可能かをみることで正確にテストすることができます。以下のプログラムでは変数の更新が含まれており、このことからこの更新が可変変数と同じブロックの中にあることがはっきりします：

```anchor sameBlock
example : Id Unit := do
  let mut x := 0
  x := x + 1
```

{lit}`:=` を使った {kw}`let` 文の名前定義の一部が {kw}`do` ブロックで、そのブロック中で更新が起こった場合はこの更新は外側のブロックの一部とはみなされません：
```anchor letBodyNotBlock
example : Id Unit := do
  let mut x := 0
  let other := do
    x := x + 1
  other
```
```anchorError letBodyNotBlock
Variable `x` cannot be mutated. Only variables declared using `let mut` can be mutated.
      If you did not intend to mutate but define `x`, consider using `let x` instead
```
しかし、{kw}`do` ブロックが {lit}`←` を使った {kw}`let` の名前定義内にある場合、これは外側のブロックの一部とみなされます。次のプログラムは正常に動きます：

```anchor letBodyArrBlock
example : Id Unit := do
  let mut x := 0
  let other ← do
    x := x + 1
  pure other
```

同じように、{kw}`do` ブロックが関数の引数に置かれている場合も外側のブロックから独立します。次のプログラムは正常に動きます：
```anchor funArgNotBlock
example : Id Unit := do
  let mut x := 0
  let addFour (y : Id Nat) := Id.run y + 4
  addFour do
    x := 5
```
```anchorError funArgNotBlock
Variable `x` cannot be mutated. Only variables declared using `let mut` can be mutated.
      If you did not intend to mutate but define `x`, consider using `let x` instead
```

{kw}`do` キーワードが完全に冗長である場合、新しいブロックは導入されません。次のプログラムは正常に動き、本節の最初のプログラムと等価です：

```anchor collapsedBlock
example : Id Unit := do
  let mut x := 0
  do x := x + 1
```

{kw}`do` の下にある（{kw}`match` や {kw}`if` で導入されるような）分岐の内容は冗長な {kw}`do` の有無にかかわらず、外側のブロックの一部とみなされます。以下のプログラムはすべて正常に動きます：

```anchor ifDoSame
example : Id Unit := do
  let mut x := 0
  if x > 2 then
    x := x + 1
```

```anchor ifDoDoSame
example : Id Unit := do
  let mut x := 0
  if x > 2 then do
    x := x + 1
```

```anchor matchDoSame
example : Id Unit := do
  let mut x := 0
  match true with
  | true => x := x + 1
  | false => x := 17
```

```anchor matchDoDoSame
example : Id Unit := do
  let mut x := 0
  match true with
  | true => do
    x := x + 1
  | false => do
    x := 17
```
同じように、{kw}`for` や {kw}`unless` 記法の一部として出てくる {kw}`do` は構文の一部に過ぎず、新しい {kw}`do` ブロックを導入するものではありません。以下のプログラムも正常に動きます：

```anchor doForSame
example : Id Unit := do
  let mut x := 0
  for y in 1...5 do
   x := x + y
```

```anchor doUnlessSame
example : Id Unit := do
  let mut x := 0
  unless 1 < 5 do
    x := x + 1
```


# 命令型か関数型か？
%%%
tag := none
%%%

Leanの {kw}`do` 記法がもたらす命令的な機能によって、多くのプログラムはRustやJava、C#のような言語によるそれと同等なプログラムと非常によく似たものになります。この類似性は命令型のアルゴリズムをLeanに翻訳する際に非常に便利です。実際にいくつかのタスクでは命令的に考えるほうがとても自然です。モナドとモナド変換子の導入により、命令型プログラムを純粋関数型言語で書くことができるようになり、モナドに特化した構文である {kw}`do` 記法（局所的に変換される可能性あり）により関数型プログラマは2つの長所を得ることができます：不変性と型システムを通じて利用可能な作用を厳密に制御することによって得られる強力な推論原理と、作用を使用するプログラムを見慣れたものにし読みやすくする構文とライブラリのコンビです。モナドとモナド変換子によって関数型プログラミングと命令型プログラミングの違いは見方の問題に帰着します。


# 演習問題
%%%
tag := "monad-transformer-do-exercises"
%%%

 * Rewrite {lit}`doug` to use {kw}`for` instead of the {anchorName doList (module:=DirTree)}`doList` function.
 * Are there other opportunities to use the features introduced in this section to improve the code? If so, use them!
