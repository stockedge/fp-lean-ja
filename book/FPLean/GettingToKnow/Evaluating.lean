module
public import VersoManual
import FPLean.Examples



open Verso.Genre Manual
open Verso Code External

open FPLean

example_module Examples.Intro

set_option verso.exampleProject "../examples"

set_option verso.exampleModule "Examples.Intro"

#doc (Manual) "式の評価" =>
%%%
tag := "evaluating"
file := "Evaluating-Expressions"
%%%


Lean を学ぶプログラマが理解すべき最も重要なことは、評価の仕組みです。評価とは、算数で行うような式の値を求めるプロセスのことです。例えば、$`15 - 6` の値は $`9`、$`2 × (3 + 1)` の値は $`8` です。後者の式の値を求めるとき、まず $`3 + 1` が $`4` に置き換えられて $`2 × 4` となります。これは簡約して $`8` にできます。数式に変数が含まれることがあります：$`x + 1` の値は、$`x` の値がわかるまで計算できません。Lean では、プログラムはまず第一に式であり、計算を考える第一の方法は、式を評価して値を求めることです。

ほとんどのプログラミング言語は_命令型_であり、プログラムは、プログラムの結果を求めるために実行されるべき一連の文で構成されています。プログラムは可変なメモリにアクセスできるので、変数が参照する値は時間とともに変化する可能性があります。可変な状態に加えて、プログラムには、ファイルの削除・ネットワーク接続の発信・例外のスローまたはキャッチ・データベースからのデータの読み込みなど、他の副作用があるかもしれません。「副作用」とは、本質的に、数学的な式を評価するモデルに従わないプログラム内で起こりうることの総称です。

しかし Lean では、プログラムは数式と同じように機能します。一度値が与えられた変数は、再代入できません。式を評価しても副作用はありません。2つの式が同じ値を持つ場合、一方を他方に置き換えても、プログラムが異なる結果を計算することはありません。これは、Lean を使ってコンソールに {lit}`Hello, world!` と書くことができないという意味ではありません。しかし I/O の実行は Lean を扱う経験の核心部分ではないとは言えるでしょう。そこで、この章では Lean を使って対話的に式を評価する方法に焦点を当て、次の章で {lit}`Hello, world!` プログラムの書き方、コンパイル方法、実行方法について説明します。

:::paragraph
Lean に式の評価をしてもらいたいとき、エディタで式の前に {kw}`#eval` と書けば結果を報告してくれます。通常、カーソルやマウスポインタを {kw}`#eval` の上に置くと結果が表示されます。例えば、

```anchor threeEval
#eval 1 + 2
```

と書くと次の値が表示されます。

```anchorInfo threeEval
3
```

:::

:::paragraph
Lean は通常の算術演算子の優先順位と結合法則に従います。つまり、

```anchor orderOfOperations
#eval 1 + 2 * 5
```

は {anchorInfo orderOfOperationsWrong}`15` ではなく {anchorInfo orderOfOperations}`11` を返します。

:::

:::paragraph
通常の数学的表記法でも、大半のプログラミング言語でも、関数をその引数に適用する際には括弧を使います（例：{lit}`f(x)`）が、Lean は単に関数をその引数の横に書きます (例：{lit}`f x`)。関数の使用は最も一般的な操作のひとつであるため、簡潔であることが重要なのです。

```
#eval String.append("Hello, ", "Lean!")
```

と書く代わりに、{anchorInfo stringAppendHello}`"Hello, Lean!"` を計算するには、関数の2つの引数を単に空白区切りで隣に書いて

```anchor stringAppendHello
#eval String.append "Hello, " "Lean!"
```

とします。
:::


:::paragraph
算術の演算順序規則で、{anchorTerm orderOfOperationsWrong}`(1 + 2) * 5` という式に括弧が必要なように、関数の引数を別の関数呼び出しで計算する場合にも括弧が必要です。例えば次の式では括弧が必要です。

```anchor stringAppendNested
#eval String.append "great " (String.append "oak " "tree")
```

そうしないと、2番目の {moduleTerm (anchor := stringAppendNested)}`String.append` は、{moduleTerm (anchor := stringAppendNested)}`"oak "` と {moduleTerm (anchor := stringAppendNested)}`"tree"` を引数として渡された関数としてではなく、最初のものの引数として解釈されてしまうからです。最初に {anchorTerm stringAppendNested}`String.append` の内部呼び出しの値が評価され、その値を {moduleTerm (anchor := stringAppendNested)}`"great "` に追加することで、最終的な値 {anchorInfo stringAppendNested}`"great oak tree"` を得ることができます。
:::

:::paragraph
命令形言語には、しばしば2種類の条件分岐があります：Bool 値に基づいてどの命令を実行するかを決定する条件_文_と、Bool 値に基づいて2つの式のうちどちらを評価するかを決定する条件_式_です。たとえば C や C++ では、条件文は {c}`if` と {c}`else` を使って書かれ、条件式は {c}`?` と {c}`:` で条件と分岐を区切る三項演算子を使って書かれます。Python では、条件文は {python}`if` で始まりますが、条件式は {python}`if` を真ん中に置きます。Lean はというと式指向の関数型言語ですから、条件文はありません。条件式のみです。条件式は {kw}`if`、{kw}`then`、{kw}`else` を使って書かれます。例えば、

```anchorEvalStep stringAppend 0
String.append "it is " (if 1 > 2 then "yes" else "no")
```

は次のように評価されます。

```anchorEvalStep stringAppend 1
String.append "it is " (if false then "yes" else "no")
```

これはさらに次のように評価され、

```anchorEvalStep stringAppend 2
String.append "it is " "no"
```

最終的に {anchorEvalStep stringAppend 3}`"it is no"` と評価されます。


:::


:::paragraph
簡潔にするために、このような一連の評価ステップを矢印で区切って書くことがあります：

```anchorEvalSteps stringAppend
String.append "it is " (if 1 > 2 then "yes" else "no")
===>
String.append "it is " (if false then "yes" else "no")
===>
String.append "it is " "no"
===>
"it is no"
```
:::


# よくあるエラー
%%%
tag := "evaluating-messages"
%%%

:::paragraph
Lean に引数のない関数適用の評価を依頼すると、エラーメッセージが表示されます。たとえば、特に

```anchor stringAppendReprFunction
#eval String.append "it is "
```

とすると、かなり長いエラーメッセージを出力します：

```anchorError stringAppendReprFunction
Could not synthesize a `ToExpr`, `Repr`, or `ToString` instance for type
  String → String
```

:::

このメッセージは、一部の引数のみ与えられた Lean 関数が、残りの引数を待つ新しい関数を返すために発生します。Lean はユーザに関数を表示することができないため、表示するように要求されるとエラーを返すのです。


# 演習問題
%%%
tag := "evaluating-exercises"
%%%

次の式の値はなんでしょうか？答えを予想してから、Lean に入力してチェックしてみましょう。

 * {anchorTerm evalEx}`42 + 19`
 * {anchorTerm evalEx}`String.append "A" (String.append "B" "C")`
 * {anchorTerm evalEx}`String.append (String.append "A" "B") "C"`
 * {anchorTerm evalEx}`if 3 == 3 then 5 else 7`
 * {anchorTerm evalEx}`if 3 == 4 then "equal" else "not equal"`
