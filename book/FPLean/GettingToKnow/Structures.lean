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

プログラムを書く最初のステップは、通常、問題領域の概念を確認し、それをコードで適切に表現することです。ドメイン概念は、他のもっと単純な概念の集まりであることがあります。そういったとき、単純な構成要素をひとつの「パッケージ」にまとめ、意味のある名前をつけると便利でしょう。Lean では、それは構造体(structure)によって実現できます。これは Rust や C の {c}`struct`、C# でいう {CSharp}`record` に対応するものです。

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

この宣言の後、{anchorName Point}`Point` は新しい構造体型になります。構造体型の値を作る典型的な方法は、中括弧の中にすべてのフィールドの値を指定することです。デカルト平面(Cartesian plane)の原点とは、{anchorName Point}`x` と {anchorName Point}`y` がともにゼロとなる場所です：

```anchor origin
def origin : Point := { x := 0.0, y := 0.0 }
```

{anchorName origin}`origin` の定義とよく似た結果が {anchorTerm originEval}`#eval origin` から出力されます。

```anchorInfo originEval
{ x := 0.000000, y := 0.000000 }
```


構造体はデータの集まりを「束ね」、名前を付けて一つの単位として扱うために存在するため、構造体の個々のフィールドを抽出できることも重要です。C 言語や Python, Rust, JavaScript のようにドット記法を用いてこれを行うことができます。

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
これを使って、構造体を引数に取る関数を定義できます。たとえば、点の加算は、元の座標の値を足し合わせて行います。次のようになるはずです：

```anchorTerm addPointsEx
#eval addPoints { x := 1.5, y := 32 } { x := -8, y := 0.2 }
```

次の結果を出力します。

```anchorInfo addPointsEx
{ x := -6.500000, y := 32.200000 }
```
:::

この関数は、{anchorName addPoints}`p1` と {anchorName addPoints}`p2` と呼ばれる2つの {anchorName Point}`Point` 型の項を引数に取ります。そして返される点は、{anchorName addPoints}`p1` と {anchorName addPoints}`p2` の両方の {anchorName addPoints}`x`、{anchorName addPoints}`y` 成分に依存しています：

```anchor addPoints
def addPoints (p1 : Point) (p2 : Point) : Point :=
  { x := p1.x + p2.x, y := p1.y + p2.y }
```


同様に、2点間の距離は、{anchorName Point}`x` 成分と {anchorName Point}`y` 成分の差の二乗和の平方根であり、次のように書くことができます：

```anchor distance
def distance (p1 : Point) (p2 : Point) : Float :=
  Float.sqrt (((p2.x - p1.x) ^ 2.0) + ((p2.y - p1.y) ^ 2.0))
```

たとえば、$`(1, 2)` と $`(5, -1)` の距離は $`5` です。

```anchorTerm evalDistance
#eval distance { x := 1.0, y := 2.0 } { x := 5.0, y := -1.0 }
```

```anchorInfo evalDistance
5.000000
```



複数の構造体に同じ名前のフィールドが存在することもありえます。3次元の点のデータ型を考えます。フィールド {anchorName Point3D}`x` と {anchorName Point3D}`y` は2次元のものと同じ名前にできます。更に同じフィールド名でインスタンス化することができます：

```anchor Point3D
structure Point3D where
  x : Float
  y : Float
  z : Float
```

```anchor origin3D
def origin3D : Point3D := { x := 0.0, y := 0.0, z := 0.0 }
```

つまり、中括弧構文を使うためには、構造体に期待される型がわかっていなければなりません。型がわからない場合、Lean は構造体をインスタンス化することができません。例として、

```anchorTerm originNoType
#check { x := 0.0, y := 0.0 }
```

は次のようなエラーになります：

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

{anchorName zeroXBad}`Point` のフィールド {anchorName zeroXBad}`x` を {anchorTerm zeroX}`0` に置き換える関数 {anchorName zeroXBad}`zeroX` を考えてみてください。だいたいのプログラミング言語では、この操作は {anchorName Point}`x` が指すメモリロケーションを新しい値で上書きすることを意味します。しかし、Lean は関数型プログラミング言語です。関数型プログラミングの界隈では、ほとんどの場合この種の文が意味するのは、「{anchorName Point}`x` フィールドが新しい値を指し、他のすべてのフィールドが元の値を指す、新しい {anchorName Point}`Point` を割り当てる」ということです。{anchorName zeroXBad}`zeroX` の実装法のひとつは、上記の記述に忠実に、{anchorName Point}`x` に新しい値を入れて、{anchorName Point}`y` を手動で移すことです：

```anchor zeroXBad
def zeroX (p : Point) : Point :=
  { x := 0, y := p.y }
```

しかし、この実装の仕方には欠点があります。まず、構造体に新しいフィールドを追加するとき、フィールドを更新しているすべての個所を修正しなければならず、保守が困難になります。第2に、構造体に同じ型のフィールドが複数含まれている場合、コピー&ペーストのコーディングによってフィールドの内容を重複させてしまったり、入れ替えてしまったりする現実的なリスクがあります。最後に、定型文を書かなければならないのでプログラムが長くなってしまいます。

Lean には、構造体の一部のフィールドを置き換え、残りをそのままにする便利な構文があります。これには、構造体の初期化で {kw}`with` キーワードを使います。変更しないフィールドの参照元は {kw}`with` の前に置き、新しいフィールドは後ろに置きます。たとえば、{anchorName zeroX}`zeroX` は新しい {anchorName Point}`x` の値だけを使って次のように書けます：

```anchor zeroX
def zeroX (p : Point) : Point :=
  { p with x := 0 }
```

この構造体を更新する構文は、既存の値は変更しておらず、既存の値とフィールドの一部を共有する新しい値を生成しているということに注意してください。{anchorName fourAndThree}`fourAndThree` という点を考えます：

```anchor fourAndThree
def fourAndThree : Point :=
  { x := 4.3, y := 3.4 }
```

それを評価し、{anchorName zeroX}`zeroX` を使って更新された値を評価し、再びそれを評価してみると、元の値が得られます：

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


実際、波括弧を使った構造体の構築構文は、内部で構造体のコンストラクタの呼び出しに変換されます。同様に、{anchorName addPoints}`x` という構文も、先ほどの {anchorName addPoints}`addPoints` の定義では {anchorName addPoints}`x` アクセサの呼び出しに変換されます。つまり、{anchorTerm originx}`#eval origin.x` と {anchorTerm originx1}`#eval Point.x origin` はどちらも以下を返します

```anchorInfo originx1
0.000000
```


アクセサドット記法は、構造体のフィールド以外にも使えます。 任意の数の引数を取る関数にも使用できます。 より一般的に、アクセサ記法は {lit}`TARGET.f ARG1 ARG2 ...` という形をしています。このとき {lit}`TARGET` の型が {lit}`T` であれば、{lit}`T.f` という関数が呼び出されます。{lit}`TARGET` は型 {lit}`T` を持つ最初の引数になります。 多くの場合これは最初の引数ですが、常にではありません。{lit}`ARG1 ARG2 ...` は順に残りの引数として与えられます。例えば {anchorName stringAppend}`String.append` は、{anchorName Inline}`String` が {anchorName stringAppendDot}`append` フィールドを持つ構造体ではないにもかかわらず、アクセサ記法を使って文字列から呼び出すことができます。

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

 * {anchorName RectangularPrism}`RectangularPrism`(角柱) という名前で、高さ、幅、奥行きの3つの {anchorName RectangularPrism}`Float` 型のフィールドを持つ構造体を定義してください。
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
