module
public import VersoManual
import FPLean.Examples

open Verso.Genre Manual
open Verso Code External

open FPLean

example_module Examples.Intro

set_option verso.exampleProject "../examples"
set_option verso.exampleModule "Examples.Intro"

#doc (Manual) "構造体" =>
%%%
tag := "structures"
file := "Structures"
%%%

The first step in writing a program is usually to identify the problem domain's concepts, and then find suitable representations for them in code.
Sometimes, a domain concept is a collection of other, simpler, concepts.
In that case, it can be convenient to group these simpler components together into a single “package”, which can then be given a meaningful name.
In Lean, this is done using _structures_, which are analogous to {c}`struct`s in C or Rust and {CSharp}`record`s in C#.

構造体を定義すると、Lean は他のどの型にも簡約できない、全く新しい型を導入します。構造体は、同じデータを含んでいても異なる概念を表している可能性があるため、他の型に簡約できない必要があります。例えば、点はデカルト座標か極座標のどちらかを使って表現しても、それぞれ浮動小数点数の組であることは同じです。別々の構造体を定義することで、APIの使用者が混同しにくくなります。

Lean の浮動小数点数型は {anchorName zeroFloat}`Float` と呼ばれます。浮動小数点数は一般的な記法で記述されます。

```anchorTerm onePointTwo
#check 1.2
```


```anchorInfo onePointTwo
1.2 : Float
```


```anchorTerm negativeLots
#check -454.2123215
```


```anchorInfo negativeLots
-454.2123215 : Float
```


```anchorTerm zeroPointZero
#check 0.0
```


```anchorInfo zeroPointZero
0.0 : Float
```

浮動小数点数が小数点付きで記述されている場合、Lean は {anchorName zeroFloat}`Float` 型だと推論します。小数点なしで書かれた場合は、型注釈が必要になることがあります。

```anchorTerm zeroNat
#check 0
```


```anchorInfo zeroNat
0 : Nat
```



```anchorTerm zeroFloat
#check (0 : Float)
```


```anchorInfo zeroFloat
0 : Float
```



デカルト点(Cartesian point)は、{anchorName Point}`x` と {anchorName Point}`y` という2つの {anchorName zeroFloat}`Float` 型のフィールドを持つ構造体です。これは {kw}`structure` キーワードを使って宣言されます。


```anchor Point
structure Point where
  x : Float
  y : Float
```

After this declaration, {anchorName Point}`Point` is a new structure type.
The typical way to create a value of a structure type is to provide values for all of its fields inside of curly braces.
The origin of a Cartesian plane is where {anchorName Point}`x` and {anchorName Point}`y` are both zero:

```anchor origin
def origin : Point := { x := 0.0, y := 0.0 }
```

The result of {anchorTerm originEval}`#eval origin` looks very much like the definition of {anchorName origin}`origin`.

```anchorInfo originEval
{ x := 0.000000, y := 0.000000 }
```


Because structures exist to “bundle up” a collection of data, naming it and treating it as a single unit, it is also important to be able to extract the individual fields of a structure.
This is done using dot notation, as in C, Python, Rust, or JavaScript.

```anchorTerm originx
#eval origin.x
```

```anchorInfo originx
0.000000
```


```anchorTerm originy
#eval origin.y
```

```anchorInfo originy
0.000000
```

:::paragraph
This can be used to define functions that take structures as arguments.
For instance, addition of points is performed by adding the underlying coordinate values.
It should be the case that

```anchorTerm addPointsEx
#eval addPoints { x := 1.5, y := 32 } { x := -8, y := 0.2 }
```

は次の文字列を返し、

```anchorInfo addPointsEx
{ x := -6.500000, y := 32.200000 }
```
:::

The function itself takes two {anchorName Point}`Point`s as arguments, called {anchorName addPoints}`p1` and {anchorName addPoints}`p2`.
The resulting point is based on the {anchorName addPoints}`x` and {anchorName addPoints}`y` fields of both {anchorName addPoints}`p1` and {anchorName addPoints}`p2`:

```anchor addPoints
def addPoints (p1 : Point) (p2 : Point) : Point :=
  { x := p1.x + p2.x, y := p1.y + p2.y }
```


同様に、2点間の距離は、{anchorName Point}`x` 成分と {anchorName Point}`y` 成分の差の二乗和の平方根であり、次のように書くことができます：

```anchor distance
def distance (p1 : Point) (p2 : Point) : Float :=
  Float.sqrt (((p2.x - p1.x) ^ 2.0) + ((p2.y - p1.y) ^ 2.0))
```

For example, the distance between $`(1, 2)` and $`(5, -1)` is $`5`:

```anchorTerm evalDistance
#eval distance { x := 1.0, y := 2.0 } { x := 5.0, y := -1.0 }
```

```anchorInfo evalDistance
5.000000
```



Multiple structures may have fields with the same names.
A three-dimensional point datatype may share the fields {anchorName Point3D}`x` and {anchorName Point3D}`y`, and be instantiated with the same field names:

```anchor Point3D
structure Point3D where
  x : Float
  y : Float
  z : Float
```

```anchor origin3D
def origin3D : Point3D := { x := 0.0, y := 0.0, z := 0.0 }
```

This means that the structure's expected type must be known in order to use the curly-brace syntax.
If the type is not known, Lean will not be able to instantiate the structure.
For example,

```anchorTerm originNoType
#check { x := 0.0, y := 0.0 }
```

は次のようなエラーになります:

```anchorError originNoType
invalid {...} notation, expected type is not known
```


いつものように、型注釈をつけることでこの状況を改善することができます。

```anchorTerm originWithAnnot
#check ({ x := 0.0, y := 0.0 } : Point)
```


```anchorInfo originWithAnnot
{ x := 0.0, y := 0.0 } : Point
```


より簡潔な書き方として、Lean では中括弧の中に構造型の注釈を入れることもできます。

```anchorTerm originWithAnnot2
#check { x := 0.0, y := 0.0 : Point}
```


```anchorInfo originWithAnnot2
{ x := 0.0, y := 0.0 } : Point
```


# 構造体の更新
%%%
tag := "updating-structures"
%%%

Imagine a function {anchorName zeroXBad}`zeroX` that replaces the {anchorName zeroXBad}`x` field of a {anchorName zeroXBad}`Point` with {anchorTerm zeroX}`0`.
In most programming language communities, this sentence would mean that the memory location pointed to by {anchorName Point}`x` was to be overwritten with a new value.
However, Lean is a functional programming language.
In functional programming communities, what is almost always meant by this kind of statement is that a fresh {anchorName Point}`Point` is allocated with the {anchorName Point}`x` field pointing to the new value, and all other fields pointing to the original values from the input.
One way to write {anchorName zeroXBad}`zeroX` is to follow this description literally, filling out the new value for {anchorName Point}`x` and manually transferring {anchorName Point}`y`:

```anchor zeroXBad
def zeroX (p : Point) : Point :=
  { x := 0, y := p.y }
```

しかし、この実装の仕方には欠点があります。まず、構造体に新しいフィールドを追加するとき、フィールドを更新しているすべての個所を修正しなければならず、保守が困難になります。第2に、構造体に同じ型のフィールドが複数含まれている場合、コピー&ペーストのコーディングによってフィールドの内容を重複させてしまったり、入れ替えてしまったりする現実的なリスクがあります。最後に、定型文を書かなければならないのでプログラムが長くなってしまいます。

Lean provides a convenient syntax for replacing some fields in a structure while leaving the others alone.
This is done by using the {kw}`with` keyword in a structure initialization.
The source of unchanged fields occurs before the {kw}`with`, and the new fields occur after.
For example, {anchorName zeroX}`zeroX` can be written with only the new {anchorName Point}`x` value:

```anchor zeroX
def zeroX (p : Point) : Point :=
  { p with x := 0 }
```

Remember that this structure update syntax does not modify existing values—it creates new values that share some fields with old values.
Given the point {anchorName fourAndThree}`fourAndThree`:

```anchor fourAndThree
def fourAndThree : Point :=
  { x := 4.3, y := 3.4 }
```

evaluating it, then evaluating an update of it using {anchorName zeroX}`zeroX`, then evaluating it again yields the original value:

```anchorTerm fourAndThreeEval
#eval fourAndThree
```


```anchorInfo fourAndThreeEval
{ x := 4.300000, y := 3.400000 }
```


```anchorTerm zeroXFourAndThreeEval
#eval zeroX fourAndThree
```


```anchorInfo zeroXFourAndThreeEval
{ x := 0.000000, y := 3.400000 }
```


```anchorTerm fourAndThreeEval
#eval fourAndThree
```


```anchorInfo fourAndThreeEval
{ x := 4.300000, y := 3.400000 }
```


構造体を更新しても元の値は変更されないので、新しい値を計算することによりコードの理解が難しくなることはありません。古い構造体への参照はすべて、変わらず同じフィールド値を参照し続けます。




# 舞台裏
%%%
tag := "behind-the-scenes"
%%%

すべての構造体には_コンストラクタ(constructor)_があります。ここで、「コンストラクタ」という用語は混乱を生むかもしれません。Java や Python におけるコンストラクタとは異なり、Lean のコンストラクタは「データ型の初期化時に実行される任意のコード」ではありません。Lean におけるコンストラクタは、新しく割り当てられたデータ構造にデータを集めて格納するだけです。データを前処理したり、無効な引数を拒否したりするカスタムコンストラクタを作ることはできません。このように「コンストラクタ」という言葉の意味は2つの文脈で異なるのですが、しかし関連はあります。


デフォルトでは {lit}`S` という名前の構造体のコンストラクタは {lit}`S.mk` という名前になります。ここで、{lit}`S` は名前空間修飾子、{lit}`mk` はコンストラクタそのものの名前です。中括弧による初期化構文を使う代わりに、コンストラクタを直接使うことができます。

```anchorTerm checkPointMk
#check Point.mk 1.5 2.8
```

しかし、一般的にこれは Lean のスタイルとして良いものと考えられていません。Lean は標準的な（中括弧を使った）構文でフィードバックを返します。

```anchorInfo checkPointMk
{ x := 1.5, y := 2.8 } : Point
```


コンストラクタは関数型を持っているため、関数が期待される場所であればどこでも使用できます。例えば、{anchorName Pointmk}`Point.mk` は2つの {anchorName Point}`Float` の項（それぞれ {anchorName Point}`x` と {anchorName Point}`y`）を受け取り、新しい {anchorName Point}`Point` を返す関数です。

```anchorTerm Pointmk
#check (Point.mk)
```

```anchorInfo Pointmk
Point.mk : Float → Float → Point
```

構造体のコンストラクタ名を上書きするには、先頭にコロン2つを付けて書きます。例えば、{anchorName Pointmk}`Point.mk` の代わりに {anchorName PointCtorNameName}`Point.point` を使うには、次のように書きます：

```anchor PointCtorName
structure Point where
  point ::
  x : Float
  y : Float
```

コンストラクタに加えて、構造体の各フィールドに対してアクセサ関数が定義されます。アクセサ関数は構造体の名前空間でフィールドと同じ名前を持っています。{anchorName Point}`Point` については、アクセサ関数 {anchorName Pointx}`Point.x` と {anchorName Pointy}`Point.y` が生成されます。

```anchorTerm Pointx
#check (Point.x)
```

```anchorInfo Pointx
Point.x : Point → Float
```

```anchorTerm Pointy
#check (Point.y)
```

```anchorInfo Pointy
Point.y : Point → Float
```


In fact, just as the curly-braced structure construction syntax is converted to a call to the structure's constructor behind the scenes, the syntax {anchorName addPoints}`x` in the prior definition of {anchorName addPoints}`addPoints` is converted into a call to the {anchorName addPoints}`x` accessor.
That is, {anchorTerm originx}`#eval origin.x` and {anchorTerm originx1}`#eval Point.x origin` both yield

```anchorInfo originx1
0.000000
```


Accessor dot notation is usable with more than just structure fields.
It can also be used for functions that take any number of arguments.
More generally, accessor notation has the form {lit}`TARGET.f ARG1 ARG2 ...`.
If {lit}`TARGET` has type {lit}`T`, the function named {lit}`T.f` is called.
{lit}`TARGET` becomes its leftmost argument of type {lit}`T`, which is often but not always the first one, and {lit}`ARG1 ARG2 ...` are provided in order as the remaining arguments.
For instance, {anchorName stringAppend}`String.append` can be invoked from a string with accessor notation, even though {anchorName Inline}`String` is not a structure with an {anchorName stringAppendDot}`append` field.

```anchorTerm stringAppendDot
#eval "one string".append " and another"
```

```anchorInfo stringAppendDot
"one string and another"
```

上記の例では {lit}`TARGET` が {anchorTerm stringAppendDot}`"one string"` に当たり、{lit}`ARG1` が {anchorTerm stringAppendDot}`" and another"` に当たります。

関数 {anchorName modifyBoth}`Point.modifyBoth` (つまり、{lit}`Point` 名前空間で定義された {anchorName modifyBothTest}`modifyBoth`) は、{anchorName Point}`Point` の全てのフィールドに関数を適用します：

```anchor modifyBoth
def Point.modifyBoth (f : Float → Float) (p : Point) : Point :=
  { x := f p.x, y := f p.y }
```

{anchorName Point}`Point` 型の引数は関数型の引数の後に来ていますが、ドット記法でも問題なく使用できます：

```anchorTerm modifyBothTest
#eval fourAndThree.modifyBoth Float.floor
```

```anchorInfo modifyBothTest
{ x := 4.000000, y := 3.000000 }
```

この例では {lit}`TARGET` は {anchorName fourAndThree}`fourAndThree` に当たり、{lit}`ARG1` は {anchorName modifyBothTest}`Float.floor` に当たります。これは、アクセサ記法のターゲットが、型が一致する最初の引数として使われ、必ずしも最初の引数として使われるとは限らないことによるものです。

# 演習問題
%%%
tag := "structure-exercises"
%%%

 * Define a structure named {anchorName RectangularPrism}`RectangularPrism` that contains the height, width, and depth of a rectangular prism, each as a {anchorName RectangularPrism}`Float`.
 * 角柱の体積を計算する関数 {anchorTerm RectangularPrism}`volume : RectangularPrism → Float` を定義してください。
 * 端点をフィールドとして、線分を表す構造体 {anchorName RectangularPrism}`Segment` を定義してください。そして線分の長さを計算する関数 {lit}`length : Segment → Float` を定義してください。なお {anchorName RectangularPrism}`Segment` のフィールドは2つ以下としてください。
 * {anchorName RectangularPrism}`RectangularPrism` の宣言により、どういう名前が導入されましたか?
 * 以下の {anchorName Hamster}`Hamster` と {anchorName Book}`Book` の宣言により、どういう名前が導入されましたか? またその型はどうなっていますか。

    ```anchor Hamster
    structure Hamster where
      name : String
      fluffy : Bool
    ```

    ```anchor Book
    structure Book where
      makeBook ::
      title : String
      author : String
      price : Float
    ```
