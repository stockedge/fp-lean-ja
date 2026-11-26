module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Monads.Do"

#doc (Manual) "モナドのための {kw}`do` 記法" =>
%%%
tag := "monad-do-notation"
file := "do--Notation-for-Monads"
%%%

モナドに基づくAPIは非常に強力ですが、匿名関数を伴った {lit}`>>=` の明示的な使用は多少煩雑さがあります。{anchorName names}`HAdd.hAdd` を呼び出す代わりに中置演算子を使うように、Leanはモナドを使うプログラムの読み書きを簡単にすることができる_{kw}`do` 記法_と呼ばれる構文を提供しています。これは {anchorName names}`IO` でプログラムを書くときに使われる {kw}`do` 記法とまったく同じもので、実際 {anchorName names}`IO` もモナドです。

In {ref "hello-world"}[Hello, World!], the {kw}`do` syntax is used to combine {anchorName names}`IO` actions, but the meaning of these programs is explained directly.
Understanding how to program with monads means that {kw}`do` can now be explained in terms of how it translates into uses of the underlying monad operators.

{kw}`do` の翻訳規則の1つ目は、{kw}`do` の中の文がただ1つの式 {anchorName doSugar1a}`E` である場合です。この場合、{kw}`do` は削除されます。
```anchor doSugar1a
do E
```
上記は以下のように訳されます。
```anchor doSugar1b
E
```

2つ目の翻訳規則は、{kw}`do` の最初の文がローカル変数を束縛する矢印付きの {kw}`let` である場合に使用されます。これは、その変数名を束縛する関数と一緒に {lit}`>>=` を使うように訳されます。したがって、
```anchor doSugar2a
 do let x ← E₁
    Stmt
    …
    Eₙ
```
は以下のように訳されます。
```anchor doSugar2b
E₁ >>= fun x =>
  do Stmt
     …
     Eₙ
```

{kw}`do` ブロックの最初の文が式の場合、その式は {anchorName names}`Unit` を返すモナドのアクションであるとみなされ、脱糖後の後続関数は {anchorName names}`Unit` コンストラクタにパターンマッチするものとなるため、
```anchor doSugar3a
  do E₁
     Stmt
     …
     Eₙ
```
は以下のように訳されます。
```anchor doSugar3b
E₁ >>= fun () =>
  do Stmt
     …
     Eₙ
```

最後に、{kw}`do` ブロックの最初の文が {lit}`:=` を使った {kw}`let` の場合、翻訳された形は普通のlet式になります。したがって、
```anchor doSugar4a
do let x := E₁
   Stmt
   …
   Eₙ
```
は以下のように訳されます。
```anchor doSugar4b
let x := E₁
do Stmt
   …
   Eₙ
```

:::paragraph
{anchorName firstThirdFifthSeventhMonad (module := Examples.Monads.Class)}`Monad` クラスを用いた {anchorName firstThirdFifthSeventhMonad (module := Examples.Monads.Class)}`firstThirdFifthSeventh` の定義は以下のようなものでした：

```anchor firstThirdFifthSeventhMonad (module := Examples.Monads.Class)
def firstThirdFifthSeventh [Monad m] (lookup : List α → Nat → m α)
    (xs : List α) : m (α × α × α × α) :=
  lookup xs 0 >>= fun first =>
  lookup xs 2 >>= fun third =>
  lookup xs 4 >>= fun fifth =>
  lookup xs 6 >>= fun seventh =>
  pure (first, third, fifth, seventh)
```
{kw}`do` 記法を使うことで、劇的に読みやすくなります：
```anchor firstThirdFifthSeventhDo
def firstThirdFifthSeventh [Monad m] (lookup : List α → Nat → m α)
    (xs : List α) : m (α × α × α × α) := do
  let first ← lookup xs 0
  let third ← lookup xs 2
  let fifth ← lookup xs 4
  let seventh ← lookup xs 6
  pure (first, third, fifth, seventh)
```
:::

:::paragraph
{anchorName mapM}`Monad` 型クラスを用いずに、木のノードに採番する関数 {anchorName numberMonadicish (module := Examples.Monads)}`number` は次のように記述しました：

```anchor numberMonadicish (module := Examples.Monads)
def number (t : BinTree α) : BinTree (Nat × α) :=
  let rec helper : BinTree α → State Nat (BinTree (Nat × α))
    | BinTree.leaf => ok BinTree.leaf
    | BinTree.branch left x right =>
      helper left ~~> fun numberedLeft =>
      get ~~> fun n =>
      set (n + 1) ~~> fun () =>
      helper right ~~> fun numberedRight =>
      ok (BinTree.branch numberedLeft (n, x) numberedRight)
  (helper t 0).snd
```
{anchorName mapM}`Monad` と {kw}`do` を用いると、定義からわずらわしさが軽減されます：

```anchor numberDo
def number (t : BinTree α) : BinTree (Nat × α) :=
  let rec helper : BinTree α → State Nat (BinTree (Nat × α))
    | BinTree.leaf => pure BinTree.leaf
    | BinTree.branch left x right => do
      let numberedLeft ← helper left
      let n ← get
      set (n + 1)
      let numberedRight ← helper right
      ok (BinTree.branch numberedLeft (n, x) numberedRight)
  (helper t 0).snd
```
:::

{anchorName names}`IO` について {kw}`do` で得られた恩恵は、ほかのモナドでも享受できます。例えば、ネストされたアクションはどのモナドでも動作します。もともとの {anchorName mapM (module:=Examples.Monads.Class)}`mapM` の定義は以下の通りです：

```anchor mapM (module := Examples.Monads.Class)
def mapM [Monad m] (f : α → m β) : List α → m (List β)
  | [] => pure []
  | x :: xs =>
    f x >>= fun hd =>
    mapM f xs >>= fun tl =>
    pure (hd :: tl)
```
{kw}`do` 記法によって、これは以下のように書くことができます：

```anchor mapM
def mapM [Monad m] (f : α → m β) : List α → m (List β)
  | [] => pure []
  | x :: xs => do
    let hd ← f x
    let tl ← mapM f xs
    pure (hd :: tl)
```
ネストされたアクションを使うことで、もとの非モナドな {anchorName names}`map` と同じくらい短い記述にすることができます：

```anchor mapMNested
def mapM [Monad m] (f : α → m β) : List α → m (List β)
  | [] => pure []
  | x :: xs => do
    pure ((← f x) :: (← mapM f xs))
```
ネストされたアクションを使うことで、{anchorName numberDoShort}`number` をより簡潔にすることができます：

```anchor numberDoShort
def increment : State Nat Nat := do
  let n ← get
  set (n + 1)
  pure n

def number (t : BinTree α) : BinTree (Nat × α) :=
  let rec helper : BinTree α → State Nat (BinTree (Nat × α))
    | BinTree.leaf => pure BinTree.leaf
    | BinTree.branch left x right => do
      pure
        (BinTree.branch
          (← helper left)
          ((← increment), x)
          (← helper right))
  (helper t 0).snd
```



# 演習問題
%%%
tag := "monad-do-notation-exercises"
%%%

 * Rewrite {anchorName evaluateM (module:=Examples.Monads.Class)}`evaluateM`, its helpers, and the different specific use cases using {kw}`do`-notation instead of explicit calls to {lit}`>>=`.
 * Rewrite {anchorName firstThirdFifthSeventhDo}`firstThirdFifthSeventh` using nested actions.
