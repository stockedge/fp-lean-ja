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

いくつかの型が特別な表現を持っているということは、それらを扱う際に注意が必要だということでもあります。これらの型のほとんどは、コンパイラによって特別に扱われる {kw}`structure` からなります。これらの構造体では、コンストラクタやフィールドアクセサを直接使用すると、高価な変換が引き起こされる可能性があります。効率的な表現と、証明で使うために設計された表現との間の変換です。

たとえば、配列は連結リストをラップする構造体として定義されています。コンパイルされたコードでは、配列は効率的な動的配列として表現されます。リストにコンストラクタ {moduleName}`Array.mk` を適用すると効率的な配列に変換されますが、この変換には線形時間がかかります。フィールドアクセサ {anchorName sequences}`toList` で配列を連結リストに戻す場合も、同様に線形時間がかかります。{anchorName sequences}`Array` のこの定義は、配列に関する証明を容易にするためだけに存在します。実際に実行するコードでは、このような変換は避けるべきです。同様に、{anchorName all}`String` はバイト配列と、そのバイトが有効な UTF-8であることの証明を含む構造体として定義されています。しかし、実行時の表現には、文字列の文字数をキャッシュするフィールドも追加で含まれています。コンストラクタはバイト配列が有効な場合にのみ適用できます。そのため、バイト列が実際に UTF-8シーケンスであるかを確認する必要はありません。ただし、文字数の計算には線形時間がかかります。アクセサ {anchorName StringDetail}`toByteArray` は新しいバイト配列オブジェクトを割り当てて元のバイトをコピーします。そのため、線形時間と線形空間がかかります。文字列の基本的な操作の多くは、コンパイラによって効率的なバージョンに置き換えられます。可能な場合は新しい文字列を割り当てず、文字列の実行時バージョンを書き換えます。


型自体と命題の証明のどちらもコンパイルされたコードからは完全に消去されます。言い換えればそれらはスペースを取らず、証明の一部として実行されていただろう計算も同様に消去されます。つまり、証明はプログラム実行中に遅い変換ステップを課されることなく、帰納的に定義されたリストとしての配列に対する便利なインタフェースを利用できます。帰納法を使って配列について証明することなども含まれます。これらの組み込み型では、データの便利な論理表現によって、プログラムが遅くなることはありません。

構造体型が非型で非証明のフィールドを1つだけ持つ場合、コンストラクタ自体が実行時に消滅し、その1つだけの引数に置き換えられます。つまり、部分型はその基本の型に対して間接的に参照する追加のレイヤーを持たずに、基本型と同じように表現されます。同様に、{anchorName all}`Fin` はメモリ上では単なる {anchorName all}`Nat` であり、{anchorName all}`Nat` や {anchorName all}`String` の異なる使用を追跡するための単一のフィールドを持つ構造体をパフォーマンスを落とすことなく作成することができます。コンストラクタに非型で非証明の引数が無い場合、コンストラクタも消滅し、ポインタが使用される定数値に置き換えられます。つまり、{anchorName all}`true` ・{anchorName all}`false` ・{anchorName all}`none` はヒープに割り当てられたオブジェクトへのポインタではなく、定数値となります。


以下の型は特別な表現を持ちます：

:::table +header
*
  * 型
  * 論理表現
  * 実行時表現

*
  * {anchorName all}`Nat`
  * 単項、各 {anchorTerm all}`Nat.succ` から1つのポインタ
  * 効率的な任意精度整数

*
  * {anchorName all}`Int`
  * 正または負の値のコンストラクタを持ち、それぞれが {anchorName all}`Nat` を含む直和型
  * 効率的な任意精度整数

*
  * {anchorTerm all}`BitVec w`
  * 適切な上限 $`2^w` を持つ {anchorName all}`Fin`
  * 効率的な任意精度整数

*
  * {anchorName all}`UInt8`, {anchorName all}`UInt16`, {anchorName all}`UInt32`, {anchorName all}`UInt64`, {anchorName all}`USize`
  * 正しい幅のビットベクタ
  * 固定精度の機械整数

*
  * {anchorName all}`Int8`, {anchorName all}`Int16`, {anchorName all}`Int32`, {anchorName all}`Int64`, {anchorName all}`ISize`
  * 同じ幅のラップされた符号なし整数
  * 固定精度の機械整数

*
  * {anchorName all}`Char`
  * 有効なコードポイントであることの証明と対になった {anchorName all}`UInt32`
  * 通常の文字型

*
  * {anchorName all}`String`
  * {anchorTerm StringDetail}`ByteArray` を {anchorTerm StringDetail}`toByteArray` という名前のフィールドに含み、配列が有効な UTF-8であることの証明も持つ構造体
  * UTF-8でエンコードされた文字列と文字数

*
  * {anchorTerm sequences}`Array α`
  * {anchorName sequences}`toList` という名前のフィールドに {anchorTerm sequences}`List α` を含む構造体
  * {anchorName sequences}`α` 値へのポインタのパック配列

*
  * {anchorTerm all}`Sort u`
  * 型
  * 完全に削除

*
  * 命題の証明
  * データの中身が何であれ根拠の一種と見なされれば命題が示唆するもの何でも
  * 完全に削除
:::


# 演習問題
%%%
tag := "runtime-special-types-exercise"
%%%

{ref "positive-numbers"}[{anchorName Pos (module := Examples.Classes)}`Pos` の定義] はLeanが {anchorName all}`Nat` を効率的な型にコンパイルすることを利用していません。実行時において、これは本質的に連結リストとなってしまいます。別の方法として、{ref "subtypes"}[部分型に関する最初の節] で説明したように、Leanの高速な {anchorName all}`Nat` 型を内部で使用できるようにする部分型を定義することができます。実行時にはこの証明は消去されます。結果の構造体はたった一つのデータフィールドを持つため、これは {anchorName Pos (module := Examples.Classes)}`Pos` の新しい表現が {anchorName all}`Nat` の表現と同じであることを意味します。

定理 {anchorTerm all}`∀ {n k : Nat}, n ≠ 0 → k ≠ 0 → n + k ≠ 0` を証明したのちに、この {anchorName Pos (module := Examples.Classes)}`Pos` の新しい表現への {anchorName all}`ToString` と {anchorName all}`Add` のインスタンスを定義してください。その次に、必要な定理を証明しながら {anchorName all}`Mul` のインスタンスを定義してください。
