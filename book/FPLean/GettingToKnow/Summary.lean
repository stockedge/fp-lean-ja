module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean


set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Intro"

#doc (Manual) "まとめ" =>
%%%
tag := "getting-to-know-summary"
file := "Summary"
%%%

# 式の評価
%%%
tag := none
%%%

Leanでは、式が評価されるときに計算も行われます。これは数式の通常のルールに従って行われます：式全体が値になるまで、通常の演算順序に従って部分式が値で置き換えられます。{kw}`if` や {kw}`match` を評価する場合、条件の値やマッチの対象が見つかるまでは枝の中の式は評価されません。

一度値が与えられると、変数は決して変化しません。これは数学と似ている一方でほとんどのプログラミング言語と異なった性質です。Leanの変数は単に値のプレースホルダであり、新しい値を書き込むことができるアドレスではありません。変数の値は {kw}`def` によるグローバル定義、{kw}`let` によるローカル定義、関数への名前付き引数、パターンマッチによって得られます。

# 関数
%%%
tag := none
%%%

Leanにおいて関数は第一級です。つまり、関数をほかの関数に引数として渡したり、変数に保存したり、ほかの値と同じように使用することができます。Leanのすべての関数は必ず1つの引数を取ります。2つ以上の引数を取る関数を実装する場合には、Leanはカリー化と呼ばれるテクニックを使います。これは複数引数のうち最初の引数を受け取ってそれ以降の引数を受け取るような関数を返すようにするものです。引数を取らない関数を実装する場合には、Leanでは {moduleName}`Unit` 型という引数として最低限の情報を持つ型を使用します。

関数の実装方法は主に以下の3つがあります：
1. Anonymous functions are written using {kw}`fun`.
   For instance, a function that swaps the fields of a {anchorName fragments}`Point` can be written {anchorTerm swapLambda}`fun (point : Point) => { x := point.y, y := point.x : Point }`
2. Very simple anonymous functions are written by placing one or more centered dots {anchorTerm subOneDots}`·` inside of parentheses.
   Each centered dot becomes an argument to the function, and the parentheses delimit its body.
   For instance, a function that subtracts one from its argument can be written as {anchorTerm subOneDots}`(· - 1)` instead of as {anchorTerm subOneDots}`fun x => x - 1`.
3. {kw}`def` か {kw}`let` に引数のリストかパターンマッチ記法を続けるようにして定義した関数。

# 型
%%%
tag := none
%%%

Lean checks that every expression has a type.
Types, such as {anchorName fragments}`Int`, {anchorName fragments}`Point`, {anchorTerm fragments}`{α : Type} → Nat → α → List α`, and {anchorTerm fragments}`Option (String ⊕ (Nat × String))`, describe the values that may eventually be found for an expression.
Like other languages, types in Lean can express lightweight specifications for programs that are checked by the Lean compiler, obviating the need for certain classes of unit test.
Unlike most languages, Lean's types can also express arbitrary mathematics, unifying the worlds of programming and theorem proving.
While using Lean for proving theorems is mostly out of scope for this book, _[Theorem Proving in Lean 4](https://leanprover.github.io/theorem_proving_in_lean4/)_ contains more information on this topic.

式の中には複数の型を指定できるものもあります。例えば、{lit}`3` は {anchorName fragments}`Int` にも {anchorName fragments}`Nat` にもなります。Leanでは、これは同じものに対して2つの異なる型あるというよりも、一つは {anchorName fragments}`Nat` 型でもう一つは {anchorName fragments}`Int` 型である2つの別々の式がたまたま同じように書かれたと理解すべきです。

Leanは自動的に型を決定できることもありますが、多くの場合、型はユーザによって提供されなければなりません。これはLeanの型システムが非常に表現力豊かだからです。仮にLeanが型を見つけることが出来たとしても、それが期待した型ではない可能性があります。{lit}`3` は {anchorName fragments}`Int` として使用されることを意図しているかもしれませんが、一切制約がない場合、Leanは {anchorName fragments}`Nat` という型を与えます。一般的に、ほとんどの型は明示的に記述し、非常に明白な型はLeanに埋めてもらうようにするとよいでしょう。これはLeanのエラーメッセージを改善し、プログラマの意図をより明確にするのに役立ちます。

Some functions or datatypes take types as arguments.
They are called _polymorphic_.
Polymorphism allows programs such as one that calculates the length of a list without caring what type the entries in the list have.
Because types are first class in Lean, polymorphism does not require any special syntax, so types are passed just like other arguments.
Naming an argument in a function type allows later types to mention that name, and when the function is applied to an argument, the type of the resulting term is found by replacing the argument's name with the actual value it was applied to.

# 構造体と帰納的型
%%%
tag := none
%%%

Leanでは {kw}`structure` や {kw}`inductive` の機能を使って、全く新しいデータ型を導入することができます。これらの新しいデータ型はたとえ定義が同じであったとしても他のデータ型と同じであるとはみなされません。データ型はその値を構築する方法を説明する_コンストラクタ_（constructor）を持ち、各コンストラクタはいくつかの引数を取ります。Leanのコンストラクタはオブジェクト指向言語のコンストラクタとは異なります：Leanのコンストラクタは、割り当てられたオブジェクトを初期化するアクティブなコードではなく、データを保持する不活性なものです。

Typically, {kw}`structure` is used to introduce a product type (that is, a type with just one constructor that takes any number of arguments), while {kw}`inductive` is used to introduce a sum type (that is, a type with many distinct constructors).
Datatypes defined with {kw}`structure` are provided with one accessor function for each field.
Both structures and inductive datatypes may be consumed with pattern matching, which exposes the values stored inside of constructors using a subset of the syntax used to call said constructors.
Pattern matching means that knowing how to create a value implies knowing how to consume it.

# Strings and Slices
%%%
tag := none
%%%

Strings are sequences of characters, which are themselves Unicode code points.
Their run-time representation consists of an array of bytes in the UTF-8 encoding and a cached character count field.
Because Lean is a pure functional language, operations such as trimming whitespace from strings would normally need to copy them.
This is avoided by having many functions on strings return {tech}[string slices], which pair a reference to a string with starting and ending positions.
Slices can be manipulated by updating these starting and ending positions, avoiding copying.

# 再帰
%%%
tag := none
%%%

定義されている名前がその定義自体で使われている場合、定義は再帰的です。Leanはプログラミング言語であると同時に対話型定理証明器であるため、再帰的定義には一定の制限があります。Leanの論理的な側面では、循環的な定義は論理的な矛盾につながる可能性があります。

In order to ensure that recursive definitions do not undermine the logical side of Lean, Lean must be able to prove that all recursive functions terminate, no matter what arguments they are called with.
In practice, this means either that recursive calls are all performed on a structurally-smaller piece of the input, which ensures that there is always progress towards a base case, or that users must provide some other evidence that the function always terminates.
Similarly, recursive inductive types are not allowed to have a constructor that takes a function _from_ the type as an argument, because this would make it possible to encode non-terminating functions.
