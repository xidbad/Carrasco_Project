# Carrasco 第3章　SL(3, ℂ) の有限部分群

[原典](../text/Carrasco_Project.pdf) の印刷ページ29–53に対応する。入口は [SL3.lean](../SL3.lean)。プロジェクト直下の `lake build SL3` で検査できる。

**SL(3, ℂ) の任意の有限部分群は、基底変換により (A)–(L) のいずれかに分類できる。** [Classification.lean](Section3_7/Classification.lean) の主定理は有限性だけを仮定する。

```lean
import SL3

example (G : Subgroup SL3C) [Finite G] :
    sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G :=
  sl3Classification G
```

[Section37.lean](Section3_7/Section37.lean) の `sl3Section37` は原典 pp.52–53 の5項を個別に示す。第4項は (E) が反例になるため、第3項に該当しないという条件を補った。詳しくは末尾の「原典どおりに書けない箇所と補足」を参照。

## フォルダ案内

PDFの節番号から探せるように、§3.1 を `Section3_1`、§3.2 を `Section3_2` と表す。基本定義は [Basic.lean](Common/Basic.lean) に置いた。分類結果から読む場合は [Section37.lean](Section3_7/Section37.lean) を開く。

| フォルダ | 内容 | 最初に開くファイル |
|---|---|---|
| [Common](Common/) | 基底変換、冪根、中心、正規部分群、剰余類の共通補題 | [Extensions.lean](Common/Extensions.lean) |
| [Section3_1](Section3_1/) | §3.1 可約群とブロック分解 (A), (B) | [Intransitive.lean](Section3_1/Intransitive.lean) |
| [Section3_2](Section3_2/) | §3.2 非原始な既約群 (C), (D) | [Imprimitive.lean](Section3_2/Imprimitive.lean) |
| [Section3_3](Section3_3/) | §3.3 不変三角形とヘッセ群 (E)–(G) | [FourTriangles.lean](Section3_3/FourTriangles.lean) |
| [Section3_4](Section3_4/) | §3.4 原始単純群 (H), (I) | [Simple.lean](Section3_4/Simple.lean) |
| [Section3_5](Section3_5/) | §3.5 中心拡大と商群 (J)–(L) | [Central.lean](Section3_5/Central.lean) |
| [Section3_6](Section3_6/) | §3.6 原始正規部分群と正規化群 | [NormalExtension.lean](Section3_6/NormalExtension.lean) |
| [Section3_7](Section3_7/) | §3.7 分類定理と原典への反例 | [Classification.lean](Section3_7/Classification.lean) |

Lean で章全体を読み込むには `import SL3` を使う。個別のファイルは `import SL3.Section3_3.Triangles` のようにフォルダ名を含めて指定する。

## 証明済みの範囲

| 原典 | 定理 | 結論 |
|---|---|---|
| §§3.1–3.2 | `sl3Section37_nonprimitive` | 原始的でない有限部分群は (A)–(D) のいずれかに共役 |
| §3.3 | `sl3Section33` | 既約かつ非原始な真の正規部分群を持つ原始群は (E)–(G) のいずれかに共役 |
| §3.3、定理32 | `sl3PrimePower` | 有限 p 群は原始的にならない |
| §§3.3–3.6 | `sl3Classification_solvable` | 可解な有限部分群は (A)–(G) のいずれかに共役 |
| §§3.4–3.5 | `sl3H_simple`、`sl3I_simple` | (H) と (I) の単純性 |
| §3.5 | `sl3JQuotient`、`sl3KQuotient`、`sl3LQuotient` | 中心の位数3のスカラー部分群による商を順に A₅、p.49 の7文字の置換群、A₆ と同定 |
| §3.6 | `sl3Section36` | §3.3 の場合を除き、(E)–(L) 型の真の正規部分群から新しい型は生じない |
| §3.7 | `sl3ExceptionalOrders`、`sl3ExceptionalPrimitive` | 8個の具体的な例外群の位数と原始性 |

| 型 | E | F | G | H | I | J | K | L |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 位数 | 108 | 216 | 648 | 60 | 168 | 180 | 504 | 1080 |

(B) は p.35 の GL(2, ℂ) の有限部分群からの像を指す。(A) と (B) の排他性は主張しない。

### 位数を使った個別の分類定理

[OrderClassification.lean](Section3_7/OrderClassification.lean) と [ProjectiveClassification.lean](Section3_7/ProjectiveClassification.lean) の次の各定理は、表の条件だけから (A)–(L) のいずれかへの共役性を示す。ここで N は有限部分群 G の位数、Z は SL(3, ℂ) の中心とする。

| 定理 | 十分条件 |
|---|---|
| `sl3Classification_of_knownOrder` | N が432未満、840・504・648のいずれかの約数、または1080の真の約数 |
| `sl3Classification_projective_lt360` | G の射影像の位数が360未満 |
| `sl3Classification_center_lt1080` | G が Z を含み、N が1080未満 |
| `sl3Classification_largePrime` | N が n pᵃ を割り、p は5を超える素数、0 < n < min(p, 360) |
| `sl3Classification_largePrimePart` | p ≥ 5 は素数、a ≥ 1、q = pᵃ とする。q が N を割り、N < q(q+1) なら (A)–(D) に限られる |
| `sl3Classification_of_refined_order_bounds` | 16 ∤ N。さらに Z ⊆ G の場合は243、405、567、1080のいずれも N を割らない |
| `sl3Classification_of_order_bounds` | 16 ∤ N。さらに Z ⊆ G の場合は81、1080のいずれも N を割らない |
| `sl3Classification_of_odd_bounds` | 16 ∤ N、かつ Z ⊈ G または 27 ∤ N |

`sl3SimpleHIOfOrderBounds` は有限完全単純原始群について、16 ∤ N なら (H) または (I) に共役であることを示す。位数25の元の不在も 525 ∤ N も仮定しない。

[Transfer288.lean](Section3_5/Transfer288.lean) の `sl3Not288` は転送準同型を使って位数288の完全単純群を排除する。これにより射影像の位数が360未満の場合に残っていた候補を除いた。

### §3.1.2　巡回拡大と位数

[BlockClassification.lean](Section3_1/BlockClassification.lean) の `sl3GL2Extension` は、有限部分群の行列式の像が巡回群であることを使い、核に生成元の持ち上げを加えると群全体が得られることを示す。`sl3BlockKernelClassification` は第2章の定理3を核に適用する。

[BlockMatrices.lean](Section3_1/BlockMatrices.lean) で第2章の行列と照合し、[CyclicExtension.lean](Section3_1/CyclicExtension.lean) の指数計算を [BlockOrders.lean](Section3_1/BlockOrders.lean) に適用した。

| 系列 | 位数 | 定理 |
|---|---|---|
| D(n,q) | 4(n−q)q | `sl3DihedralBlockOrder` |
| Tₘ | 24m | `sl3TetraBlockOrder` |
| Oₘ | 48m | `sl3OctaBlockOrder` |
| Iₘ | 120m | `sl3IcosaBlockOrder` |

`sl3BlockListCounterexample` は位数6の非可換群を構成する。共役によって (A) にはならず、上の4系列はすべて位数が4の倍数なのでこの例を含まない。従って (B) 全体を4系列で置き換えることはできない。

### §§3.4–3.5　位数と共役性

- [Sixteen.lean](Section3_4/Sixteen.lean) と [FourthRoots.lean](Section3_4/FourthRoots.lean) で定理42の第2項を証明した。`sl3Theorem42Two` は位数が16の倍数なら位数8の元があるか、基底変換で diag(i,i,−1) となる元があることを示す。位数8の可換部分群を同時対角化し、4乗根を対角成分とする16通りの行列の中で三つの平行移動を比較する。
- [FiveDistinct.lean](Section3_4/FiveDistinct.lean) の `sl3Theorem38Primitive` は定理38を有限原始群について証明する。位数5で固有値が重複する元から、[ScalarTen.lean](Section3_4/ScalarTen.lean) の2次ブロックの計算で位数10の重複固有値をもつ元を得る。[ProjectiveBlock.lean](Section3_4/ProjectiveBlock.lean) と [TenPair.lean](Section3_4/TenPair.lean) を使って共役な二元を SL(2, ℂ) に持ち上げると、位数20の元が生じて矛盾する。位数6の元に関する仮定は不要である。
- [PrimeDistinct.lean](Section3_4/PrimeDistinct.lean) では任意の素数 p ≥ 5 に対して、有限原始群の位数 p の元が相異なる固有値を持つことを示した。二つの固有値の比を使い、任意の p 部分群の巡回性を `sl3PrimeCyclic` で証明した。`sl3PrimePartLower` はシロー部分群の個数から群の位数の下界を与える。
- [TraceWeight.lean](Section3_4/TraceWeight.lean) の `sl3TraceTotal` は、既約な有限群でトレースの絶対値の二乗を全元にわたって足すと群の位数に等しいことを示す。可換部分群では一次指標に分解し、平均が3以上であることを示す。
- [TraceDensity.lean](Section3_4/TraceDensity.lean) は有限原始群の位数を割る各素数 p ≥ 5 について、位数が p の倍数である元の重みの合計が全体の4/7以上となることを示す。異なる二素数ではこれらの集合が交わる。`sl3PrimeProduct` は交わりの元の冪を取り、二素数の積を位数とする元を構成する。特に `sl3Theorem41ThirtyFive` が定理41のうち分類に必要な場合を与える。
- [LargePrimeBound.lean](Section3_4/LargePrimeBound.lean) の `sl3LargePrimeAction` は、7より大きい素因数 p について、シロー p 部分群の正規化群が誘導する共役作用の位数が3となることを示す。16 ∤ N のもとで、`sl3SimplePrimeBound` は非自明なスカラーを含まない完全単純原始群に対し、`sl3CenterPrimeBound` は中心を含み243 ∤ N となる原始群に対し、素因数が7以下であることを導く。
- [CentralBounds.lean](Section3_5/CentralBounds.lean) の `sl3CentralFiveOrSeven` は中心を含む完全原始群でスカラー商が単純な場合を扱う。16 ∤ N、81 ∣ N、243 ∤ N なら5または7が N を割る。従って405または567が N を割る。
- [FiveSylow.lean](Section3_4/FiveSylow.lean) の `sl3FiveRequires21` は、非自明なスカラーを含まない有限完全単純原始群について、素因数が7以下かつ16が位数を割らないとき、25が位数を割れば3と7の両方も位数を割ることを示す。
- [PrimeNormalizer.lean](Section3_4/PrimeNormalizer.lean) は、巡回シロー部分群の正規化群による共役作用の像の位数を、忠実な指標を使って高々3と評価する。[PrimeOverlap.lean](Section3_4/PrimeOverlap.lean) は、位数が二つの素数で割り切れる元があれば、中心化群が可換という条件のもとで対応するシロー部分群の個数が等しいことを示す。
- [PrimeDensity.lean](Section3_4/PrimeDensity.lean) の `sl3EqualCounts` は、3、5、7 のすべてが N を割る場合を扱う。各素数で位数が割り切れる元の割合は順に 1/3、2/5、2/7 以上なので、三集合のうち二つは交わる。[NoTwentyFive.lean](Section3_4/NoTwentyFive.lean) の `sl3SimpleNo25` は、25 が N を割ると仮定すると、どの二つの個数が等しくてもシロー部分群の個数の合同条件に反することを示す。
- [NormalPowers.lean](Section3_4/NormalPowers.lean) の `sl3Corollary37` はこの結果から位数25の元を排除する。`sl3TwoPartOfNormal` は位数16の場合の両分岐を扱う。
- [RegularSylow.lean](Section3_4/RegularSylow.lean) の `sl3RegularCount` は、位数 p の各元の中心化群が可換なら、シロー p 部分群の個数がその部分群の位数を法として1に合同であることを示す。[SevenSylow.lean](Section3_4/SevenSylow.lean) と [NineIndex.lean](Section3_4/NineIndex.lean) で、単純群の場合に位数49と9の元の排除を残りの条件から導いた。位数504の候補は [SimpleOrders.lean](Section3_5/SimpleOrders.lean) で除く。
- [BinaryTwenty.lean](Section3_4/BinaryTwenty.lean) の `sl3BinaryNoTwenty` は、互いに可換でない位数5の二元を持つ SL(2, ℂ) の有限部分群に位数20の元がないことを示す。
- [NinthRoots.lean](Section3_4/NinthRoots.lean) は定理42の第1項に反例を与える。そこで [CubeBound.lean](Section3_4/CubeBound.lean)、[EightyOne.lean](Section3_4/EightyOne.lean)、[ScalarCube.lean](Section3_4/ScalarCube.lean) で p.50 に必要な代替命題を証明した。中心を含む位数81の群は位数27の元をもつか、基底変換後に U を含む。
- [OrbitThirtyFive.lean](Section3_4/OrbitThirtyFive.lean) の `sl3No35At36` は、シロー5部分群が36個の場合、位数35の元があれば36点への作用に奇置換が現れ、完全性に反することを示す。[CentralBounds.lean](Section3_5/CentralBounds.lean) の `sl3CentralNo35` は、素因数が7以下で、スカラー商の位数が16でも27でも割り切れないとき、中心を含む有限完全原始群で位数35の元を排除する。
- [CentralBounds.lean](Section3_5/CentralBounds.lean) の `sl3CentralThree` は位数81の部分群についての二択を商の位数が27の倍数の場合に適用する。`sl3CentralNoSquare` は他の位数条件のもとで、5と7のうち群の位数を割る素数に対応するシロー部分群の個数が216を割ることを使い、25と49のどちらも群の位数を割らないと示す。`sl3CentralLargePrime` は Sylow 3 部分群の個数から3より大きい素因数の存在を示す。`sl3CentralDivisors` は定理36と43を使って、商の位数が360または504を割ることを示す。
- [SimpleSylow.lean](Section3_4/SimpleSylow.lean) の `sl3NoOrder35` と `sl3NoDiv35` は、位数が840を割る有限完全単純群で、位数35の元の存在と群の位数が35の倍数となる可能性を排除する。p.48 で必要な結論を Sylow 部分群への作用から証明した。系40と定理41の一般形は使わない。
- [Order60.lean](Section3_4/Order60.lean) と [Model8.lean](Section3_4/Model8.lean) は、位数60、168の完全単純群をそれぞれ (H)、(I) と同型で同定する。後者では8点への作用と p.49 の7点への作用を対応させる。
- [Icosahedral.lean](Section3_4/Icosahedral.lean) の `sl3Simple60` と [Klein168.lean](Section3_4/Klein168.lean) の `sl3Simple168` はトレースを照合し、[Characters.lean](Section3_4/Characters.lean) を使って共役性を示す。
- [Cole.lean](Section3_5/Cole.lean) の `sl3ColeEight` は p.50 で必要な位数504の完全単純群の Sylow 2 部分群が基本アーベル群であることを示す。[ColeSylow.lean](Section3_5/ColeSylow.lean) で Sylow 部分群の個数、[ColeCentralizers.lean](Section3_5/ColeCentralizers.lean) で中心化群の位数を求める。[ColeCounting.lean](Section3_5/ColeCounting.lean) の数え上げにより、位数が2の冪である元は高々64個となる。
- [ValentinerSylow.lean](Section3_5/ValentinerSylow.lean) の `sl3ValentinerSylow` は、位数360の単純商をもつ完全群で、Sylow 3 部分群の正規化群の逆像を (E) に共役で移す。商での指数は10、逆像の位数は108である。
- [ValentinerTwo.lean](Section3_5/ValentinerTwo.lean) は (E) を含む位数1080の群で、V を含む Sylow 2 部分群から (E) の外の元 x を選ぶ。x は ⟨V⟩ を正規化し、x² は ⟨V⟩ に属し、x は V² と可換である。
- [ValentinerPerfect.lean](Section3_6/ValentinerPerfect.lean) は生成関係から (L) の完全性を示し、(L) も基底変換後に (E) を含むことを証明する。`sl3ValentinerMatch` は両群が (E) とその外の1元を共有すれば一致することを示す。

## 原始群の分類を完成させる3つの証明

[Classification.lean](Section3_7/Classification.lean) の `sl3PrimitiveCases : SL3PrimitiveCases` は次の3項目を証明し、`sl3Classification` に渡す。

- `simpleInputs` は [TraceReduction.lean](Section3_4/TraceReduction.lean) の `sl3TwoInputs`。代数的整数のトレースを標数2に還元し、すべての y について tr(xy) = tr(y) となる x が正規2群をなすことを使う。位数8の元の4乗と diag(i,i,−1) に共役な元の2乗がこの群に入る。
- `centralInputs` は同じ証明を標数3で用いた `sl3NormalTwentySeven` と、[CyclotomicTrace.lean](Section3_4/CyclotomicTrace.lean) の `sl3Theorem43` を加える。後者は g, Ug, U²g のトレースの関係式に円分体の自己同型を適用し、位数45または63の元の存在を導く。
- `central360` は [ValentinerClassification.lean](Section3_6/ValentinerClassification.lean) の `sl3Central360`。[ValentinerTrace.lean](Section3_5/ValentinerTrace.lean) で7乗に対応する自己同型を使い、[ValentinerFrame.lean](Section3_5/ValentinerFrame.lean) で V を反転する元の行列を2種類に絞る。[ValentinerOrbit.lean](Section3_5/ValentinerOrbit.lean) で (F) を含む場合を指数5の矛盾で除き、残る行列を (L) と共通の形に揃えて `sl3ValentinerMatch` を適用する。

`#print axioms sl3Classification` と `#print axioms sl3Section37` の依存先はいずれも `propext`、`Classical.choice`、`Quot.sound` のみ。

原典 p.45 は定理35の証明を概略にとどめ、定理36、39、41–43 も外部文献を参照する。候補の位数と同型を確認しても、同じ位数の任意の行列群がその候補に共役であるとは結論できない。

## ファイルの読み順

各ファイルの import は mathlib、共通モジュール、節番号の昇順に並べる。各節からは、共通モジュールを経由する場合も含め、同じ節かそれ以前の節だけを読み込む。

- [BasisChange.lean](Common/BasisChange.lean) は §§3.1–3.2 の基底変換、[RootsOfUnity.lean](Common/RootsOfUnity.lean) は生成行列に使う冪根、[Center.lean](Common/Center.lean) は例45と中心の位数、[Diagonal.lean](Common/Diagonal.lean) は対角行列の中心化群を扱う。
- [Basic.lean](Common/Basic.lean) は定義17–26、[Reducible.lean](Section3_1/Reducible.lean) は平均内積と不変補空間、[Intransitive.lean](Section3_1/Intransitive.lean) と [BlockFamilies.lean](Section3_1/BlockFamilies.lean) は (A), (B) のブロック行列、[Imprimitive.lean](Section3_2/Imprimitive.lean) と [Coordinates.lean](Section3_2/Coordinates.lean) は定理27の置換作用と (C), (D) の標準形を扱う。
- [Triangles.lean](Section3_3/Triangles.lean) は注意30の因数分解と V, U, P の作用を検証する。[Hessian.lean](Section3_3/Hessian.lean)、[HessianRelations.lean](Section3_3/HessianRelations.lean)、[HessianOrders.lean](Section3_3/HessianOrders.lean) は C′ から (G) までの生成元、関係式、指数を与える。
- [NormalWeights.lean](Common/NormalWeights.lean)、[NormalReduction.lean](Common/NormalReduction.lean) は補題31と可約正規部分群の扱い。[MonomialDerived.lean](Section3_3/MonomialDerived.lean) と [FourTriangles.lean](Section3_3/FourTriangles.lean) は注意30で省略された対角部分の限定を交換子と固有空間で補う。[HessianLines.lean](Section3_3/HessianLines.lean) で C′ の直線系と共役による移し替えを扱い、[HessianNormalizer.lean](Section3_3/HessianNormalizer.lean) で C′ の正規化群を (G) と同定する。[HessianChain.lean](Section3_3/HessianChain.lean)、[TriangleFixed.lean](Section3_3/TriangleFixed.lean)、[TriangleLift.lean](Section3_3/TriangleLift.lean) が三角形を固定する場合を除き、V と Q を復元する。
- [Simple.lean](Section3_4/Simple.lean)、[SimpleRelations.lean](Section3_4/SimpleRelations.lean)、[SimpleOrders.lean](Section3_4/SimpleOrders.lean) は (H), (I) の行列と剰余類。[Permutations.lean](Section3_4/Permutations.lean) は行列と置換の生成元を対にした部分群の両射影から同型を構成する。[Simplicity.lean](Section3_4/Simplicity.lean) は (I) の商で関係式を調べる。
- [Central.lean](Section3_5/Central.lean)、[CentralOrders.lean](Section3_5/CentralOrders.lean)、[ValentinerRelations.lean](Section3_5/ValentinerRelations.lean)、[Valentiner.lean](Section3_5/Valentiner.lean) は (J)–(L) の生成元と位数。[ProjectiveModels.lean](Section3_5/ProjectiveModels.lean) が各商の同型と単純性（K の場合は `sl3KQuotient_simple`）を示し、特に (L) では6個の剰余類への作用の核を求める。
- [Multipliers.lean](Section3_4/Multipliers.lean) は同時対角化と重複する対角成分。[ElementaryTwo.lean](Section3_5/ElementaryTwo.lean) は商での基本アーベル2群の排除。[PerfectReduction.lean](Common/PerfectReduction.lean) は完全群への帰着。[CentralIndex.lean](Section3_5/CentralIndex.lean) は転送準同型で完全群の商の位数が9の倍数になることを補う。[SmallSimple.lean](Section3_4/SmallSimple.lean) は上記の位数制約を仮定し、Sylow 部分群の個数と剰余類作用から p.48 の60と168へ絞る。[SimpleQuotient.lean](Section3_5/SimpleQuotient.lean) は p.50 の単純商への帰着と、位数の候補を360と504に絞る計算を扱う。
- [HessianNormal.lean](Section3_6/HessianNormal.lean)、[SylowAction.lean](Section3_6/SylowAction.lean)、[SimpleNormalizers.lean](Section3_6/SimpleNormalizers.lean)、[CentralNormalizers.lean](Section3_6/CentralNormalizers.lean)、[ValentinerCosets.lean](Section3_6/ValentinerCosets.lean)、[ValentinerNormalizer.lean](Section3_6/ValentinerNormalizer.lean)、[NormalExtension.lean](Section3_6/NormalExtension.lean) は §3.6 の各正規部分群からの拡大を扱う。可解な原始群を §3.3 に帰着する `sl3PrimitiveSolvable` は [HessianNormal.lean](Section3_6/HessianNormal.lean) に置く。
- [Review.lean](Section3_7/Review.lean) と [PrimitiveModels.lean](Section3_7/PrimitiveModels.lean) は例外群の位数、原始性、p.53 の反例をまとめる。
- [Extensions.lean](Common/Extensions.lean)、[Pair.lean](Common/Pair.lean)、[Cosets.lean](Common/Cosets.lean)、[Triple.lean](Common/Triple.lean) は指数や剰余類を計算する共通補題。

## 原典どおりに書けない箇所と補足

- p.30 の (F) の215は §3.3.2 の216と異なる。生成元から216を証明した。
- 定理27と p.42 の置換作用では核が非自明になり得る。元の群と置換像を区別した。
- p.47 定理42第1項は φ = 3 で反例がある。`sl3Theorem42Counterexample` の群は、9乗根からなる行列式1の対角行列群と座標を巡回させる T で生成する。中心を含み、位数は 81 × 3 = 243 だが、全元の9乗が単位元なので位数27の元をもたない。これは一般の線形群についての主張への反例であり、原始群の分類そのものへの反例ではない。
- p.49 の (I) では ε₇ を exp(2πi/7) とし、分母に −(a+b+c) を用いた。`sl3Den7_sq` でその平方が −7 になることを確認した。行列式1を満たす符号を選び、置換の合成順に合わせて (142)(356) の逆を用いた。
- p.51 の (L) の A₅ は (H) とした。原典の (I) は位数168であり、同ページの306は |A₆| = 360 と一致しない。
- p.52 の (H) の拡大について、`sl3Page52_J` は (J) が (H) を指数3の真の正規部分群として含む原始群であることを証明する。本文の位数の議論はこの拡大を考慮する必要がある。§3.6 では Sylow 部分群の共役性と行列から正規化群を直接計算した。
- p.53 第4項を単独の含意として読むと (E) が反例となる。`sl3ReviewCounterexample` は (E) が原始的で、可約な位数3の正規部分群を持ち、(J)–(L) のどれにも共役でないことを証明する。第4項には第3項に該当しないという条件を加えた。
