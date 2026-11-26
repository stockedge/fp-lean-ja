module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

example_module Examples.Intro

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Intro"


#doc (Manual) "型" =>
%%%
tag := "getting-to-know-types"
file := "Types"
%%%

型は計算できる値に基づいてプログラムを分類します。型がプログラムの中で果たす役割は多岐に渡ります：

 1. 型により、コンパイラが値のメモリ内表現について判断できるようになります。

 2. 型は、プログラマが自分の意図を他者に伝えるのに役立ちます。また型は、関数の入力と出力に対する軽量な仕様として機能します。コンパイラはプログラムがこの仕様を満たすことを保証します。

 3. 型は文字列に数字を足してしまうようなミスを未然に防ぎ、プログラムに必要なテストの数を減らすことができます。

 4. 型は Lean のコンパイラが補助コードを自動生成するのを助け、ボイラープレートを減らすことができます。

Lean の型システムは非常に表現力に富んでいます。型によって「このソート関数は入力の並べ替えを返す」というような強力な仕様や、「この関数は引数の値によって戻り値の型が異なる」というような柔軟な仕様をエンコードすることができます。型システムは、数学の定理を証明するための本格的な論理として使うこともできます。しかし、この最先端の表現力があっても、より単純な型が不要になるわけではありません。単純な型を理解することは、より高度な機能を使うための前提条件です。

:::paragraph
Lean のすべてのプログラムは型を持たなければなりません。特に、すべての式は評価される前に型を持っていなければいけません。これまでの例では、Lean は自分で型を推測することができましたが、時には型を提供する必要があります。型の指定は括弧の中でコロン演算子を使って行います：

```anchor onePlusTwoEval
#eval (1 + 2 : Nat)
```


ここで {anchorName onePlusTwoEval}`Nat` は自然数の型で、任意精度の符号なし整数です。Lean では、{anchorName onePlusTwoEval}`Nat` は非負整数リテラルのデフォルト型です。このデフォルトの型は必ずしも最良の選択ではありません。C 言語では、符号なし整数は、引き算の結果が0未満になる場合、表現可能な最大の数までアンダーフローします。しかし {anchorName onePlusTwoEval}`Nat` 型は任意の大きさの符号なし整数を表現できますから、アンダーフローすべき最大の数が存在しません。したがって、{anchorName onePlusTwoEval}`Nat` の引き算は、そうでなければ答えが負になるはずのときに {anchorName Nat}`zero` を返します。例えば

```anchor oneMinusTwoEval
#eval (1 - 2 : Nat)
```

は {lit}`-1` ではなく {anchorInfo oneMinusTwoEval}`0` を返します。負の整数を表現できる型を使うには、型を直接指定します：

```anchor oneMinusTwoIntEval
#eval (1 - 2 : Int)
```

この型では、結果は予想通り {anchorInfo oneMinusTwoIntEval}`-1` です。
:::

:::paragraph
式を評価せずに型を確かめるには、{kw}`#eval` の代わりに {kw}`#check` を使います。例えば

```anchor oneMinusTwoIntType
#check (1 - 2 : Int)
```

は、実際の引き算は実行せず、{anchorInfo oneMinusTwoIntType}`1 - 2 : Int` を報告します。
:::

:::paragraph
プログラムに型が与えられない場合、{kw}`#check` も {kw}`#eval` もエラーを返します。例えば：

```anchor stringAppendList
#check String.append ["hello", " "] "world"
```

というコードは下記のエラーを出力します。

```anchorError stringAppendList
Application type mismatch: The argument
  ["hello", " "]
has type
  List String
but is expected to have type
  String
in the application
  String.append ["hello", " "]
```

{anchorName stringAppendList}`String.append` の第1引数は文字列であることが期待されていますが、代わりに文字列のリストが代入されているからです。
:::
