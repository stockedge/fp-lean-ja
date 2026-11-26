module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Classes"

set_option pp.rawOnError true

#doc (Manual) "型強制" =>
%%%
tag := "coercions"
file := "Coercions"
%%%


In mathematics, it is common to use the same symbol to stand for different aspects of some object in different contexts.
For example, if a ring is referred to in a context where a set is expected, then it is understood that the ring's underlying set is what's intended.
In programming languages, it is common to have rules to automatically translate values of one type into values of another type.
Java allows a {java}`byte` to be automatically promoted to an {java}`int`, and Kotlin allows a non-nullable type to be used in a context that expects a nullable version of the type.

In Lean, both purposes are served by a mechanism called {deftech}_coercions_.
When Lean encounters an expression of one type in a context that expects a different type, it will attempt to coerce the expression before reporting a type error.
Unlike Java, C, and Kotlin, the coercions are extensible by defining instances of type classes.

# Strings and Paths
%%%
tag := "string-path-coercion"
%%%

In the {ref "handling-input"}[source code to {lit}`feline`], a {moduleName}`String` is converted to a {moduleName}`FilePath` using the anonymous constructor syntax.
In fact, this was not necessary: Lean defines a coercion from {moduleName}`String` to {moduleName}`FilePath`, so a string can be used in a position where a path is expected.
Even though the function {anchorTerm readFile}`IO.FS.readFile` has type {anchorTerm readFile}`System.FilePath → IO String`, the following code is accepted by Lean:

```anchor fileDumper
def fileDumper : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  stdout.putStr "Which file? "
  stdout.flush
  let f := (← stdin.getLine).trimAscii.copy
  stdout.putStrLn s!"'The file {f}' contains:"
  stdout.putStrLn (← IO.FS.readFile f)
```
{moduleName}`String.trimAscii` removes leading and trailing whitespace from a string, returning a {tech}[string slice] that is converted back to a string using {moduleName}`String.Slice.copy`.
On the last line of {anchorName fileDumper}`fileDumper`, the coercion from {moduleName}`String` to {moduleName}`FilePath` automatically converts {anchorName fileDumper}`f`, so it is not necessary to write {lit}`IO.FS.readFile ⟨f⟩`.

# 正の整数
%%%
tag := "positive-number-coercion"
%%%

Every positive number corresponds to a natural number.
The function {anchorName posToNat}`Pos.toNat` that was defined earlier converts a {moduleName}`Pos` to the corresponding {moduleName}`Nat`:

```anchor posToNat
def Pos.toNat : Pos → Nat
  | Pos.one => 1
  | Pos.succ n => n.toNat + 1
```
The function {anchorName drop}`List.drop`, with type {anchorTerm drop}`{α : Type} → Nat → List α → List α`, removes a prefix of a list.
Applying {anchorName drop}`List.drop` to a {moduleName}`Pos`, however, leads to a type error:
```anchorTerm dropPos
[1, 2, 3, 4].drop (2 : Pos)
```
```anchorError dropPos
Application type mismatch: The argument
  2
has type
  Pos
but is expected to have type
  Nat
in the application
  List.drop 2
```
{anchorName drop}`List.drop` の作者はこのメソッドを型クラスのメソッドにしなかったため、新しいインスタンスを定義してオーバーロードすることはできません。

:::paragraph
型クラス {moduleName}`Coe` は、ある型から別の型への強制についてオーバーロードのされ方を記述します：

```anchor Coe
class Coe (α : Type) (β : Type) where
  coe : α → β
```
{anchorTerm CoePosNat}`Coe Pos Nat` のインスタンスを定義するだけで先ほどのコードは動くようになります：

```anchor CoePosNat
instance : Coe Pos Nat where
  coe x := x.toNat
```
```anchor dropPosCoe
#eval [1, 2, 3, 4].drop (2 : Pos)
```
```anchorInfo dropPosCoe
[3, 4]
```
{kw}`#check` を使うと、この裏側で行われたインスタンス検索の結果を見ることができます：
```anchor checkDropPosCoe
#check [1, 2, 3, 4].drop (2 : Pos)
```
```anchorInfo checkDropPosCoe
List.drop (Pos.toNat 2) [1, 2, 3, 4] : List Nat
```
:::

# 型強制の連鎖
%%%
tag := "chaining-coercions"
%%%

Leanが型強制を検索する時、小さい強制の連鎖から強制を組み立てようとします。例えば、{anchorName chapterIntro}`Nat` から {anchorName chapterIntro}`Int` への強制が標準で実装されています。このインスタンスと {anchorTerm CoePosNat}`Coe Pos Nat` インスタンスを組み合わせると、以下のようなコードがコンパイラに受理されます：

```anchor posInt
def oneInt : Int := Pos.one
```
この定義は {anchorTerm CoePosNat}`Pos` から {anchorTerm CoePosNat}`Nat` へのものと、{anchorTerm CoePosNat}`Nat` から {anchorTerm chapterIntro}`Int` へのものの2つの強制を使用しています。

Leanのコンパイラは循環的な強制があってもはまってしまうことはありません。例えば、2つの型 {anchorName CoercionCycle}`A` と {anchorName CoercionCycle}`B` が互いに強制することができても、その相互の強制を使って以下の強制の筋道を見つけることができます：

```anchor CoercionCycle
inductive A where
  | a

inductive B where
  | b

instance : Coe A B where
  coe _ := B.b

instance : Coe B A where
  coe _ := A.a

instance : Coe Unit A where
  coe _ := A.a

def coercedToB : B := ()
```
Remember: the double parentheses {anchorTerm CoercionCycle}`()` is short for the constructor {anchorName chapterIntro}`Unit.unit`.
After deriving a {anchorTerm ReprBTm}`Repr B` instance with {anchorTerm ReprB}`deriving instance Repr for B`,
```anchor coercedToBEval
#eval coercedToB
```
は以下の結果になります：
```anchorInfo coercedToBEval
B.b
```

:::paragraph
{anchorName CoeOption}`Option` 型はC#とKotlinのnullable型と同じように扱えます：{anchorName NEListGetHuh}`none` コンストラクタは値がないことを表しています。Leanの標準ライブラリは任意の型 {anchorName CoeOption}`α` から値を {anchorName CoeOption}`some` で包む {anchorTerm CoeOption}`Option α` への型強制が定義されています。これにより、オプション型は {anchorName CoeOption}`some` を省略することができるため、よりnullable型に似た方法で使うことができます。例えば、リストの最後の要素を見つける関数 {anchorName lastHuh}`List.last?` は戻り値 {anchorName lastHuh}`x` を {anchorName CoeOption}`some` で囲むことなく記述することができます：

```anchor lastHuh
def List.last? : List α → Option α
  | [] => none
  | [x] => x
  | _ :: x :: xs => last? (x :: xs)
```
インスタンス検索がこの強制を見つけ、引数を {anchorName CoeOption}`some` で包む {anchorName Coe}`coe` の呼び出しを挿入します。これらの強制は連鎖させることができるので、{anchorName CoeOption}`Option` をネストして使用しても、ネストした {anchorName CoeOption}`some` コンストラクタを必要としません：

```anchor perhapsPerhapsPerhaps
def perhapsPerhapsPerhaps : Option (Option (Option String)) :=
  "Please don't tell me"
```
:::

:::paragraph
型強制が自動的に有効になるのは、Leanが推論した型とプログラムの他の部分から要求された型との間にミスマッチが発生した場合だけです。そのほかのエラーの場合、強制は作動しません。例えば、インスタンスが見つからないというエラーの場合、強制は使用されません：
```anchor ofNatBeforeCoe
def perhapsPerhapsPerhapsNat : Option (Option (Option Nat)) :=
  392
```
```anchorError ofNatBeforeCoe
failed to synthesize instance of type class
  OfNat (Option (Option (Option Nat))) 392
numerals are polymorphic in Lean, but the numeral `392` cannot be used in a context where the expected type is
  Option (Option (Option Nat))
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
:::

:::paragraph
これは {moduleName}`OfNat` に使用する型を手動で指定することで回避できます：

```anchor perhapsPerhapsPerhapsNat
def perhapsPerhapsPerhapsNat : Option (Option (Option Nat)) :=
  (392 : Nat)
```
さらに、強制は上向き矢印によって手動で挿入することもできます：

```anchor perhapsPerhapsPerhapsNatUp
def perhapsPerhapsPerhapsNat : Option (Option (Option Nat)) :=
  ↑(392 : Nat)
```
いくつかのケースにおいて、これはLeanが正しいインスタンスを見つけることができるようにするために使用できます。また、プログラマの意図をより明確にすることもできます。
:::

# 空でないリストと依存強制
%%%
tag := "CoeDep"
%%%

An instance of {anchorTerm chapterIntro}`Coe α β` makes sense when the type {anchorName chapterIntro}`β` has a value that can represent each value from the type {anchorName chapterIntro}`α`.
Coercing from {moduleName}`Nat` to {moduleName}`Int` makes sense, because the type {moduleName}`Int` contains all the natural numbers, but a coercion from {moduleName}`Int` to {moduleName}`Nat` is a poor idea because {moduleName}`Nat` does not contain the negative numbers.
Similarly, a coercion from non-empty lists to ordinary lists makes sense because the {moduleName}`List` type can represent every non-empty list:

```anchor CoeNEList
instance : Coe (NonEmptyList α) (List α) where
  coe
    | { head := x, tail := xs } => x :: xs
```
これによって空でないリストに {moduleName}`List` のすべてのAPIの利用が許可されます。

一方で、 {anchorTerm coeNope}`Coe (List α) (NonEmptyList α)` のインスタンスを書くことは不可能です。なぜなら、空でないリストは空リストを表現できないからです。この制限は_依存強制_（dependent coercions）と呼ばれる別バージョンの強制を使うことで回避できます。依存強制は、ある型から別の型への強制が特定の値の強制がどのように行われるかということに依存する場合に使用できます。ちょうど、{anchorName OfNat}`OfNat` 型クラスがオーバーロードされる特定の {moduleName}`Nat` をパラメータとして受け取るように、依存強制は強制される値をパラメータとして受け取ります：

```anchor CoeDep
class CoeDep (α : Type) (x : α) (β : Type) where
  coe : β
```
これにより、値にさらに型クラスの制約を課すか、特定のコンストラクタを直接書くことによって特定の値だけを選択できることができます。例えば、実際には空でない {moduleName}`List` は {moduleName}`NonEmptyList` に強制することができます：

```anchor CoeDepListNEList
instance : CoeDep (List α) (x :: xs) (NonEmptyList α) where
  coe := { head := x, tail := xs }
```

# 型への強制
%%%
tag := "CoeSort"
%%%

In mathematics, it is common to have a concept that consists of a set equipped with additional structure.
For example, a monoid is some set $`S`, an element $`s` of $`S`, and an associative binary operator on $`S`, such that $`s` is neutral on the left and right of the operator.
$`S` is referred to as the “carrier set” of the monoid.
The natural numbers with zero and addition form a monoid, because addition is associative and adding zero to any number is the identity.
Similarly, the natural numbers with one and multiplication also form a monoid.
Monoids are also widely used in functional programming: lists, the empty list, and the append operator form a monoid, as do strings, the empty string, and string append:

```anchor Monoid
structure Monoid where
  Carrier : Type
  neutral : Carrier
  op : Carrier → Carrier → Carrier

def natMulMonoid : Monoid :=
  { Carrier := Nat, neutral := 1, op := (· * ·) }

def natAddMonoid : Monoid :=
  { Carrier := Nat, neutral := 0, op := (· + ·) }

def stringMonoid : Monoid :=
  { Carrier := String, neutral := "", op := String.append }

def listMonoid (α : Type) : Monoid :=
  { Carrier := List α, neutral := [], op := List.append }
```
モノイドが与えられると、一度の走査でリストの要素をモノイドの台集合に変換し、モノイドの演算子を使ってそれらを結合する {anchorName firstFoldMap}`foldMap` 関数を書くことができます。モノイドは中立元を持つので、リストが空の時に対応する値が自然に存在し、また演算子が結合的であるため、関数の利用者は再帰関数が左から右へか、右から左へ要素を結合するかを気にする必要はありません。

```anchor firstFoldMap
def foldMap (M : Monoid) (f : α → M.Carrier) (xs : List α) : M.Carrier :=
  let rec go (soFar : M.Carrier) : List α → M.Carrier
    | [] => soFar
    | y :: ys => go (M.op soFar (f y)) ys
  go M.neutral xs
```

モノイドは3つの個別の情報から構成されているにも関わらず、その集合を参照する際にはモノイドの名前だけを参照するのが一般的です。「A をモノイドとし、_x_と_y_をその台集合の要素とする」というよりも「_A_をモノイドとし、_x_と_y_を_A_の要素とする」と言う方が一般的です。この慣習は、モノイドからその台集合への新しい種類の強制を定義することでLeanにおいて実装することができます。

{anchorName CoeMonoid}`CoeSort` クラスは {anchorName CoePosNat}`Coe` クラスと似ていますが、強制の対象は {anchorTerm chapterIntro}`Type` や {anchorTerm chapterIntro}`Prop` といった_ソート_（sort）でなければなりません。Leanにおいて_ソート_という用語は型自体を分類する型を指します。ここで分類される型は、それ自体がデータを分類する型を分類する {anchorTerm Coe}`Type` と、それ自体が根拠の真偽を分類する命題を分類する {anchorTerm chapterIntro}`Prop` です。型の不一致が発生した時に {anchorName CoePosNat}`Coe` がチェックされるように、{anchorName CoeMonoid}`CoeSort` はソートが期待されるコンテキストでソート以外のものが提示されたときに使用されます。

モノイドからその台集合への強制はその台の展開で行われます：

```anchor CoeMonoid
instance : CoeSort Monoid Type where
  coe m := m.Carrier
```
この強制により、型注釈はいくぶん仰々しさが軽減されます：

```anchor foldMap
def foldMap (M : Monoid) (f : α → M) (xs : List α) : M :=
  let rec go (soFar : M) : List α → M
    | [] => soFar
    | y :: ys => go (M.op soFar (f y)) ys
  go M.neutral xs
```

{anchorName CoeMonoid}`CoeSort` のもう一つ便利な例は、{anchorName types}`Bool` と {anchorTerm chapterIntro}`Prop` の間のギャップを埋めるために使用されます。{ref "equality-and-ordering"}[順序と同値についての節] で説明したように、Leanの {kw}`if` 式は条件が {anchorName types}`Bool` ではなく、決定可能な命題であることを期待します。しかし、プログラムは通常、真偽値に基づいて分岐する必要があります。2種類の {kw}`if` 式を用意する代わりに、Leanの標準ライブラリは {anchorName types}`Bool` から問題の {anchorName types}`Bool` が {anchorName types}`true` に等しいという命題への強制を定義しています：

```anchor CoeBoolProp
instance : CoeSort Bool Prop where
  coe b := b = true
```
ここで、問題のソートは {anchorTerm chapterIntro}`Type` ではなく {anchorTerm chapterIntro}`Prop` です。

# 関数への強制
%%%
tag := "CoeFun"
%%%

プログラミングでよく使われるデータ型の多くは、関数とその関数に関する追加情報で構成されています。例えば、関数はログに表示するための名前や、何かしらの設定データを伴っているかもしれません。さらに、{anchorName Monoid}`Monoid` の例と同じように、構造体のフィールドに型を置くことは、ある演算を実装する方法が複数あり、型クラスが許可するよりも手動で制御する必要があるような状況で意味を持つことがあります。例えば、JSONシリアライザが出力する値について他のアプリケーションにて特定のフォーマットを期待することがあるため、その場合は詳細が重要になります。時には関数自体が設定データだけから導出可能な場合もあります。

{anchorName CoeFun}`CoeFun` と呼ばれる型クラスは、値を非関数型から関数型に変換することができます。{anchorName CoeFun}`CoeFun` には2つのパラメータがあります：1つ目は関数に変換したい値の型で、2つ目は出力パラメータで対象となる関数型を正確に決定するものです。

```anchor CoeFun
class CoeFun (α : Type) (makeFunctionType : outParam (α → Type)) where
  coe : (x : α) → makeFunctionType x
```
2番目のパラメータは、それ自体が型を計算する関数です。Leanでは、型は第一級であり、他のものと同じように関数に渡したり関数から返したりすることができます。

例えば、引数に定数を加算する関数は、実際の関数を定義する代わりに、加算する量のラッパーとして表現することができます：

```anchor Adder
structure Adder where
  howMuch : Nat
```
引数に5を加える関数は、{anchorName Adder}`howMuch` フィールドに {anchorTerm add5}`5` を持ちます：

```anchor add5
def add5 : Adder := ⟨5⟩
```
この {anchorName Adder}`Adder` 型は関数ではないので、引数に適用するとエラーになります：
```anchor add5notfun
#eval add5 3
```
```anchorError add5notfun
Function expected at
  add5
but this term has type
  Adder

Note: Expected a function because this term is being applied to the argument
  3
```
{anchorName CoeFunAdder}`CoeFun` インスタンスを定義すると、Leanはこの加算器を {anchorTerm CoeFunAdder}`Nat → Nat` 型の関数に変換します：

```anchor CoeFunAdder
instance : CoeFun Adder (fun _ => Nat → Nat) where
  coe a := (· + a.howMuch)
```
```anchor add53
#eval add5 3
```
```anchorInfo add53
8
```
すべての {anchorName CoeFunAdder}`Adder` は {anchorTerm CoeFunAdder}`Nat → Nat` 関数に変換されるべきなので、{anchorName CoeFunAdder}`CoeFun` の2番目のパラメータの引数は無視されています。

:::paragraph
正しい関数型を決定するために値そのものが必要な場合、{anchorName CoeFunAdder}`CoeFun` の2番目のパラメータは無視されなくなります。例えば、以下のようなJSON値の表現があるとします：

```anchor JSON
inductive JSON where
  | true : JSON
  | false : JSON
  | null : JSON
  | string : String → JSON
  | number : Float → JSON
  | object : List (String × JSON) → JSON
  | array : List JSON → JSON
```
JSONのシリアライザは、シリアライズするコードそのものとともにシリアライズ方法についての型を格納する構造体です：

```anchor Serializer
structure Serializer where
  Contents : Type
  serialize : Contents → JSON
```
文字列用のシリアライザは、渡された文字列を {anchorName StrSer}`JSON.string` コンストラクタでつつむだけです：

```anchor StrSer
def Str : Serializer :=
  { Contents := String,
    serialize := JSON.string
  }
```
:::

:::paragraph
JSONシリアライザを、引数をシリアライズする関数として見るには、シリアライズ可能なデータの内部型を抽出する必要があります：

```anchor CoeFunSer
instance : CoeFun Serializer (fun s => s.Contents → JSON) where
  coe s := s.serialize
```
このインスタンスにより、シリアライザを引数に直接適用することができます：

```anchor buildResponse
def buildResponse (title : String) (R : Serializer)
    (record : R.Contents) : JSON :=
  JSON.object [
    ("title", JSON.string title),
    ("status", JSON.number 200),
    ("record", R record)
  ]
```
このシリアライザは {anchorName buildResponseOut}`buildResponse` に直接渡すことができます：
```anchor buildResponseOut
#eval buildResponse "Functional Programming in Lean" Str "Programming is fun!"
```
```anchorInfo buildResponseOut
JSON.object
  [("title", JSON.string "Functional Programming in Lean"),
   ("status", JSON.number 200.000000),
   ("record", JSON.string "Programming is fun!")]
```
:::

## 余談：文字列としてのJSON
%%%
tag := "json-string"
%%%

LeanのオブジェクトとしてエンコードされたJSONを理解するのは少し難しいかもしれません。シリアライズされたレスポンスが期待されたものであることを確認するために、{anchorName JSON}`JSON` から {anchorName dropDecimals}`String` への簡単なコンバータを書くと便利です。最初のステップは、数値の表示を単純化することです。{anchorName JSON}`JSON` は整数と浮動小数点数を区別しないため、{anchorName JSON}`Float` 型は両方を表現するために使用されます。Leanでは、{anchorName chapterIntro}`Float.toString` は末尾に0を含みます：
```anchor fiveZeros
#eval (5 : Float).toString
```
```anchorInfo fiveZeros
"5.000000"
```
この解決策は、0をすべて削除し、小数点以下を削除することで表示を綺麗にする小さな関数を書くことです：

```anchor dropDecimals
def dropDecimals (numString : String) : String :=
  if numString.contains '.' then
    let noTrailingZeros := numString.dropEndWhile (· == '0')
    (noTrailingZeros.dropEndWhile (· == '.')).copy
  else numString
```
With this definition, {anchorTerm dropDecimalExample}`dropDecimals (5 : Float).toString` yields {anchorTerm dropDecimalExample}`5`, and {anchorTerm dropDecimalExample2}`dropDecimals (5.2 : Float).toString` yields {anchorTerm dropDecimalExample2}`5.2`.

次のステップは、区切り文字を挟んだ文字列のリストを追加する補助関数を定義することです：

```anchor Stringseparate
def String.separate (sep : String) (strings : List String) : String :=
  match strings with
  | [] => ""
  | x :: xs => String.join (x :: xs.map (sep ++ ·))
```
This function is useful to account for comma-separated elements in JSON arrays and objects.
{anchorTerm sep2ex}`", ".separate ["1", "2"]` yields {anchorInfo sep2ex}`"1, 2"`, {anchorTerm sep1ex}`", ".separate ["1"]` yields {anchorInfo sep1ex}`"1"`, and {anchorTerm sep0ex}`", ".separate []` yields {anchorInfo sep0ex}`""`.
In the Lean standard library, this function is called {anchorName chapterIntro}`String.intercalate`.

Finally, a string escaping procedure is needed for JSON strings, so that the Lean string containing {anchorTerm chapterIntro}`"Hello!"` can be output as {anchorTerm escapeQuotes}`"\"Hello!\""`.
Fortunately, the Lean compiler contains an internal function for escaping JSON strings already, called {anchorName escapeQuotes}`Lean.Json.escape`.
To access this function, add {lit}`import Lean` to the beginning of your file.

{anchorName JSONasString}`JSON` の値から文字列を出力する関数が {kw}`partial` と宣言されているのは、Leanがその関数の終了を確認できないためです。これは、{anchorName JSONasString}`asString` への再帰呼び出しが、{anchorName chapterIntro}`List.map` によって適用される関数の中で発生するためです。この再帰呼び出しの仕方が複雑であるために、Leanは再帰的呼び出しがちゃんと小さい値に対して実行されていることを確認できません。JSON文字列を生成するだけでよく、その処理について数学的に推論する必要がないアプリケーションでは、関数が {kw}`partial` であってもめったに問題になることはありません。

```anchor JSONasString
partial def JSON.asString (val : JSON) : String :=
  match val with
  | true => "true"
  | false => "false"
  | null => "null"
  | string s => "\"" ++ Lean.Json.escape s ++ "\""
  | number n => dropDecimals n.toString
  | object members =>
    let memberToString mem :=
      "\"" ++ Lean.Json.escape mem.fst ++ "\": " ++ asString mem.snd
    "{" ++ ", ".separate (members.map memberToString) ++ "}"
  | array elements =>
    "[" ++ ", ".separate (elements.map asString) ++ "]"
```
この定義により、シリアライズされた結果は読みやすくなります：
```anchor buildResponseStr
#eval (buildResponse "Functional Programming in Lean" Str "Programming is fun!").asString
```
```anchorInfo buildResponseStr
"{\"title\": \"Functional Programming in Lean\", \"status\": 200, \"record\": \"Programming is fun!\"}"
```


# 見るかもしれないメッセージ
%%%
tag := "coercion-messages"
%%%

自然数リテラルは {anchorName OfNat}`OfNat` 型クラスでオーバーロードされます。強制はインスタンスが見つからない場合ではなく、型が一致しない場合に発生するため、型の {anchorName OfNat}`OfNat` インスタンスが見つからなくても {moduleName}`Nat` からの強制が適用されることはありません：
```anchor ofNatBeforeCoe
def perhapsPerhapsPerhapsNat : Option (Option (Option Nat)) :=
  392
```
```anchorError ofNatBeforeCoe
failed to synthesize instance of type class
  OfNat (Option (Option (Option Nat))) 392
numerals are polymorphic in Lean, but the numeral `392` cannot be used in a context where the expected type is
  Option (Option (Option Nat))
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

# 設計上の考慮事項
%%%
tag := "coercion-design-considerations"
%%%

強制は強力なツールであるが、責任をもって使用すべきです。一方で、モデル化したいドメインにおける日常的なルールにAPIを自然に従わせることが可能です。これは手動で変換を行う関数の官僚的な濫用と、明確なプログラムとの違いになり得ます。AbelsonとSussmanは_Structure and Interpretation of Computer Programs_ (MIT Press, 1996)の序文でこのように書いています。

> > プログラムは人間が読むために書かれ、機械が実行するために付随的に書かれなければならない。 （Programs must be written for people to read, and only incidentally for machines to execute.）

賢く使用された型強制は、ドメインのエキスパートとの対話の基礎となる、読みやすいコードを実現する貴重な手段です。しかし、強制に大きく依存するAPIには、いくつかの重要な制限があります。読者がライブラリで強制を利用したい際には、その前にこれらの制限についてよく考えてください。

まず第一に、型強制はLeanが関係するすべての型を知るのに十分な型情報が利用可能なコンテキストでのみ適用されます。というのも強制の型クラスには出力パラメータが無いからです。これは関数の戻り値の型注釈が、型エラーとうまく適用された強制との違いになることを意味します。例えば、空でないリストからリストへの強制は以下のプログラムを動作させます：

```anchor lastSpiderA
def lastSpider : Option String :=
  List.getLast? idahoSpiders
```
一方で、型注釈が省略された場合、結果の型が不明であるため、Leanは強制を見つけることができません：
```anchor lastSpiderB
def lastSpider :=
  List.getLast? idahoSpiders
```
```anchorError lastSpiderB
Application type mismatch: The argument
  idahoSpiders
has type
  NonEmptyList String
but is expected to have type
  List ?m.3
in the application
  List.getLast? idahoSpiders
```
より一般的には、何らかの理由で強制が適用されなかった場合、ユーザには元の型エラーが返され、強制の連鎖のデバッグを難しくします。

最後に、フィールドのアクセサ記法のコンテキストでは、強制は適用されません。つまり、強制する必要がある式とそうでない式の間にはまだ重要な違いがあり、この違いはAPIの利用者にも見えるということです。
