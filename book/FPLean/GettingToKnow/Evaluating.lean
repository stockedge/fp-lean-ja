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


The most important thing to understand as a programmer learning Lean is how evaluation works.
Evaluation is the process of finding the value of an expression, just as one does in arithmetic.
For instance, the value of $`15 - 6` is $`9` and the value of $`2 × (3 + 1)` is $`8`.
To find the value of the latter expression, $`3 + 1` is first replaced by $`4`, yielding $`2 × 4`, which itself can be reduced to $`8`.
Sometimes, mathematical expressions contain variables: the value of $`x + 1` cannot be computed until we know what the value of $`x` is.
In Lean, programs are first and foremost expressions, and the primary way to think about computation is as evaluating expressions to find their values.

ほとんどのプログラミング言語は_命令型_であり、プログラムは、プログラムの結果を求めるために実行されるべき一連の文で構成されています。プログラムは可変なメモリにアクセスできるので、変数が参照する値は時間とともに変化する可能性があります。可変な状態に加えて、プログラムには、ファイルの削除・ネットワーク接続の発信・例外のスローまたはキャッチ・データベースからのデータの読み込みなど、他の副作用があるかもしれません。「副作用」とは、本質的に、数学的な式を評価するモデルに従わないプログラム内で起こりうることの総称です。

In Lean, however, programs work the same way as mathematical expressions.
Once given a value, variables cannot be reassigned. Evaluating an expression cannot have side effects.
If two expressions have the same value, then replacing one with the other will not cause the program to compute a different result.
This does not mean that Lean cannot be used to write {lit}`Hello, world!` to the console, but performing I/O is not a core part of the experience of using Lean in the same way.
Thus, this chapter focuses on how to evaluate expressions interactively with Lean, while the next chapter describes how to write, compile, and run the {lit}`Hello, world!` program.

:::paragraph
Lean に式の評価をしてもらいたいとき、エディタで式の前に {kw}`#eval` と書けば結果を報告してくれます。通常、カーソルやマウスポインタを {kw}`#eval` の上に置くと結果が表示されます。例えば、

```anchor threeEval
#eval 1 + 2
```

yields the value

```anchorInfo threeEval
3
```

:::

:::paragraph
Lean は通常の算術演算子の優先順位と結合法則に従います。つまり、

```anchor orderOfOperations
#eval 1 + 2 * 5
```

yields the value {anchorInfo orderOfOperations}`11` rather than {anchorInfo orderOfOperationsWrong}`15`.

:::

:::paragraph
While both ordinary mathematical notation and the majority of programming languages use parentheses (e.g. {lit}`f(x)`) to apply a function to its arguments, Lean simply writes the function next to its arguments (e.g. {lit}`f x`).
Function application is one of the most common operations, so it pays to keep it concise.
Rather than writing

```
#eval String.append("Hello, ", "Lean!")
```

to compute {anchorInfo stringAppendHello}`"Hello, Lean!"`, one would instead write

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

because otherwise the second {moduleTerm (anchor := stringAppendNested)}`String.append` would be interpreted as an argument to the first, rather than as a function being passed {moduleTerm (anchor := stringAppendNested)}`"oak "` and {moduleTerm (anchor := stringAppendNested)}`"tree"` as arguments.
The value of the inner {anchorTerm stringAppendNested}`String.append` call must be found first, after which it can be appended to {moduleTerm (anchor := stringAppendNested)}`"great "`, yielding the final value {anchorInfo stringAppendNested}`"great oak tree"`.
:::

:::paragraph
Imperative languages often have two kinds of conditional: a conditional _statement_ that determines which instructions to carry out based on a Boolean value, and a conditional _expression_ that determines which of two expressions to evaluate based on a Boolean value.
For instance, in C and C++, the conditional statement is written using {c}`if` and {c}`else`, while the conditional expression is written with a ternary operator in which {c}`?` and {c}`:` separate the condition from the branches.
In Python, the conditional statement begins with {python}`if`, while the conditional expression puts {python}`if` in the middle.
Because Lean is an expression-oriented functional language, there are no conditional statements, only conditional expressions.
They are written using {kw}`if`, {kw}`then`, and {kw}`else`.
For example,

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

which finally evaluates to {anchorEvalStep stringAppend 3}`"it is no"`.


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

What are the values of the following expressions? Work them out by hand,
then enter them into Lean to check your work.

 * {anchorTerm evalEx}`42 + 19`
 * {anchorTerm evalEx}`String.append "A" (String.append "B" "C")`
 * {anchorTerm evalEx}`String.append (String.append "A" "B") "C"`
 * {anchorTerm evalEx}`if 3 == 3 then 5 else 7`
 * {anchorTerm evalEx}`if 3 == 4 then "equal" else "not equal"`
