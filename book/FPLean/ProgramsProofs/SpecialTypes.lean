module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso.Code.External

open FPLean

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.SpecialTypes"

#doc (Manual) "特別な型" =>
%%%
tag := "runtime-special-types"
file := "Special-Types"
%%%

メモリ上でのデータ表現を理解することは非常に重要です。通常、このような表現はデータ型の定義から理解することができます。各コンストラクタはタグと参照カウントを含むヘッダを持つメモリ上のオブジェクトに対応します。コンストラクタの引数はそれぞれ対応するオブジェクトへのポインタで表されます。言い換えると、{anchorName all}`List` は本当に連結リストであり、{kw}`structure` からフィールドを取り出すことはまさにポインタを追跡することになります。

しかし、このルールにはいくつかの重要な例外があります。いくつかの型はコンパイラによって特別に扱われます。例えば、{anchorName all}`UInt32` 型は {anchorTerm all}`Fin (2 ^ 32)` として定義されていますが、実行時には機械語に基づく実際のネイティブ実装に置き換えられます。同様に、{anchorName all}`Nat` の定義が {anchorTerm all}`List Unit` に似た実装を示唆している一方で、実際の実行時の表現においては、十分に小さい数には即座に機械語を使用し、大きい数には効率的な任意精度の算術ライブラリを使用します。Leanのコンパイラはパターンマッチを使用する定義をこの表現に適した演算に変換し、加算や減算のような演算の呼び出しには基礎となる算術ライブラリの高速な演算にマッピングされます。この結果、足し算は加算する値の大きさに比例して時間がかかるようなものになるべくもありません。

The fact that some types have special representations also means that care is needed when working with them.
Most of these types consist of a {kw}`structure` that is treated specially by the compiler.
With these structures, using the constructor or the field accessors directly can trigger expensive conversions between efficient representations and representations designed for use in proofs.

For example, arrays are defined as structures that wrap linked lists.
In compiled code, they are represented as efficient dynamic arrays, and applying the constructor {moduleName}`Array.mk` to a list converts the list to such an efficient array, which takes linear time.
The field accessor {anchorName sequences}`toList` converts the array back to a linked list, which also takes linear time.
This definition of {anchorName sequences}`Array` exists entirely to make it easier to prove things about arrays, and these conversions should be avoided in code that is intended to be run.
Similarly, {anchorName all}`String` is defined as a structure that contains an array of bytes together with a proof that the bytes are valid UTF-8, but the run-time representation additionally includes a field that caches the number of characters in the string.
Applying the constructor to a byte array can only be done when the byte array is valid, so there's no need to check that the bytes are in fact a UTF-8 sequence, but the character count is computed in linear time.
The accessor {anchorName StringDetail}`toByteArray` allocates a new byte array object and copies the underlying bytes, taking linear time and space.
Many of the basic operations on strings are replaced by the compiler with efficient versions that mutate the run-time version of the string when possible instead of allocating a new one.


Both types themselves and proofs of propositions are completely erased from compiled code.
In other words, they take up no space, and any computations that might have been performed as part of a proof are similarly erased.
This means that proofs can take advantage of the convenient interface to arrays as inductively-defined lists, including using induction to prove things about them, without imposing slow conversion steps while the program is running.
For these built-in types, a convenient logical representation of the data does not imply that the program must be slow.

構造体型が非型で非証明のフィールドを1つだけ持つ場合、コンストラクタ自体が実行時に消滅し、その1つだけの引数に置き換えられます。つまり、部分型はその基本の型に対して間接的に参照する追加のレイヤーを持たずに、基本型と同じように表現されます。同様に、{anchorName all}`Fin` はメモリ上では単なる {anchorName all}`Nat` であり、{anchorName all}`Nat` や {anchorName all}`String` の異なる使用を追跡するための単一のフィールドを持つ構造体をパフォーマンスを落とすことなく作成することができます。コンストラクタに非型で非証明の引数が無い場合、コンストラクタも消滅し、ポインタが使用される定数値に置き換えられます。つまり、{anchorName all}`true` ・{anchorName all}`false` ・{anchorName all}`none` はヒープに割り当てられたオブジェクトへのポインタではなく、定数値となります。


以下の型は特別な表現を持ちます：

:::table +header
*
  * Type
  * Logical representation
  * Run-time Representation

*
  * {anchorName all}`Nat`
  * Unary, with one pointer from each {anchorTerm all}`Nat.succ`
  * Efficient arbitrary-precision integers

*
  * {anchorName all}`Int`
  * A sum type with constructors for positive or negative values, each containing a {anchorName all}`Nat`
  * Efficient arbitrary-precision integers

*
  * {anchorTerm all}`BitVec w`
  * A {anchorName all}`Fin` with an appropriate bound $`2^w`
  * Efficient arbitrary-precision integers

*
  * {anchorName all}`UInt8`, {anchorName all}`UInt16`, {anchorName all}`UInt32`, {anchorName all}`UInt64`, {anchorName all}`USize`
  * A bitvector of the correct width
  * Fixed-precision machine integers

*
  * {anchorName all}`Int8`, {anchorName all}`Int16`, {anchorName all}`Int32`, {anchorName all}`Int64`, {anchorName all}`ISize`
  * A wrapped unsigned integer of the same width
  * Fixed-precision machine integers

*
  * {anchorName all}`Char`
  * A {anchorName all}`UInt32` paired with a proof that it's a valid code point
  * Ordinary characters

*
  * {anchorName all}`String`
  * A structure that contains a {anchorTerm StringDetail}`ByteArray` in a field called {anchorTerm StringDetail}`toByteArray`, along with a proof that the array is valid UTF-8
  * UTF-8-encoded string and character count

*
  * {anchorTerm sequences}`Array α`
  * A structure that contains a {anchorTerm sequences}`List α` in a field called {anchorName sequences}`toList`
  * Packed arrays of pointers to {anchorName sequences}`α` values

*
  * {anchorTerm all}`Sort u`
  * A type
  * Erased completely

*
  * Proofs of propositions
  * Whatever data is suggested by the proposition when considered as a type of evidence
  * Erased completely
:::


# 演習問題
%%%
tag := "runtime-special-types-exercise"
%%%

{ref "positive-numbers"}[{anchorName Pos (module := Examples.Classes)}`Pos` の定義] はLeanが {anchorName all}`Nat` を効率的な型にコンパイルすることを利用していません。実行時において、これは本質的に連結リストとなってしまいます。別の方法として、{ref "subtypes"}[部分型に関する最初の節] で説明したように、Leanの高速な {anchorName all}`Nat` 型を内部で使用できるようにする部分型を定義することができます。実行時にはこの証明は消去されます。結果の構造体はたった一つのデータフィールドを持つため、これは {anchorName Pos (module := Examples.Classes)}`Pos` の新しい表現が {anchorName all}`Nat` の表現と同じであることを意味します。

定理 {anchorTerm all}`∀ {n k : Nat}, n ≠ 0 → k ≠ 0 → n + k ≠ 0` を証明したのちに、この {anchorName Pos (module := Examples.Classes)}`Pos` の新しい表現への {anchorName all}`ToString` と {anchorName all}`Add` のインスタンスを定義してください。その次に、必要な定理を証明しながら {anchorName all}`Mul` のインスタンスを定義してください。
