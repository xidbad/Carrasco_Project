# Carrasco 第3章　SL(3, ℂ) の有限部分群

[原典](../text/Carrasco_Project.pdf) の印刷ページ29–53に対応する。入口は [SL3.lean](../SL3.lean)。プロジェクト直下の `lake build SL3` で検査できる。

**全有限部分群についての分類は条件付き。** [Section37.lean](Section3.7/Section37.lean) の `sl3Section37` は原典の5項を並べ、第4項の条件を補ったもの。第1–3項は追加仮定なしで証明した。第4–5項と [Classification.lean](Section3.7/Classification.lean) の `sl3Classification_of_primitiveCases` には未証明の入力 `SL3PrimitiveCases` が必要になる。

## フォルダ案内

PDFの節番号から探せるように、§3.1 を `Section3.1`、§3.2 を `Section3.2` と表す。基本定義は [Basic.lean](Basic.lean) に置いた。分類結果から読む場合は [Section37.lean](Section3.7/Section37.lean) を開く。

| フォルダ | 内容 | 最初に開くファイル |
|---|---|---|
| [Common](Common/) | 基底変換、冪根、中心、正規部分群、剰余類の共通補題 | [Extensions.lean](Common/Extensions.lean) |
| [Section3.1](Section3.1/) | §3.1 可約群とブロック分解 (A), (B) | [Intransitive.lean](Section3.1/Intransitive.lean) |
| [Section3.2](Section3.2/) | §3.2 非原始な既約群 (C), (D) | [Imprimitive.lean](Section3.2/Imprimitive.lean) |
| [Section3.3](Section3.3/) | §3.3 不変三角形とヘッセ群 (E)–(G) | [FourTriangles.lean](Section3.3/FourTriangles.lean) |
| [Section3.4](Section3.4/) | §3.4 原始単純群 (H), (I) | [Simple.lean](Section3.4/Simple.lean) |
| [Section3.5](Section3.5/) | §3.5 中心拡大と商群 (J)–(L) | [Central.lean](Section3.5/Central.lean) |
| [Section3.6](Section3.6/) | §3.6 原始正規部分群と正規化群 | [NormalExtension.lean](Section3.6/NormalExtension.lean) |
| [Section3.7](Section3.7/) | §3.7 分類定理、仮定、反例 | [Classification.lean](Section3.7/Classification.lean) |

Lean で章全体を読み込むには `import SL3` を使う。個別のファイルは `import SL3.«Section3.3».Triangles` のようにフォルダ名を含めて指定する。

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

(B) は p.35 の GL(2, ℂ) の有限部分群からの像を指す。(A) と (B) の排他性は主張しない。§3.1.2 の4系列はパラメータと生成元、像への同型を定義した。各位数公式と GL(2, ℂ) の4系列への分類は未証明。

## 未証明の入力

[Classification.lean](Section3.7/Classification.lean) では以下の6項目を命題の引数として明記した。これらを与える定理はまだない。`#print axioms` は証明中の公理を表示するが、定理の引数を証明済みにするものではない。

| フィールド | 原典と残る内容 |
|---|---|
| `simpleBounds` | pp.45–48 の素因数と元の位数への制約。[SimpleRestrictions.lean](Section3.4/SimpleRestrictions.lean) の `SL3SimpleBounds` に定理35、系37、定理38、系40、定理41の必要箇所と16が群の位数を割らない条件を分離 |
| `simple60` | 位数60の原始単純群の行列表示を (H) に共役で同定 |
| `simple168` | 位数168の原始単純群の行列表示を (I) に共役で同定 |
| `centralBounds` | p.50 の単純商の位数が216、360、504のいずれかを割るという制約 |
| `cole` | 原典が Cole (1893) から引用した、位数504の単純群には位数8の基本アーベル2群が存在するという結果 |
| `central360` | 商の位数が360の原始完全群の行列表示を (L) に共役で同定 |

原典 p.45 は定理35の証明を概略にとどめ、定理36、39、41–43 も外部文献を参照する。候補の位数と同型を確認しても、同じ位数の任意の行列群がその候補に共役であるとは結論できない。

## ファイルの読み順

フォルダ名に含まれるピリオドを区切りと区別するため、Lean の import では節名を `« »` で囲む。各ファイルの import は mathlib、共通モジュール、節番号の昇順に並べる。各節からは、共通モジュールを経由する場合も含め、同じ節かそれ以前の節だけを読み込む。

- [BasisChange.lean](Common/BasisChange.lean) は §§3.1–3.2 の基底変換、[RootsOfUnity.lean](Common/RootsOfUnity.lean) は生成行列に使う冪根、[Center.lean](Common/Center.lean) は例45と中心の位数、[Diagonal.lean](Common/Diagonal.lean) は対角行列の中心化群を扱う。
- [Basic.lean](Basic.lean) は定義17–26、[Reducible.lean](Section3.1/Reducible.lean) は平均内積と不変補空間、[Intransitive.lean](Section3.1/Intransitive.lean) と [BlockFamilies.lean](Section3.1/BlockFamilies.lean) は (A), (B) のブロック行列、[Imprimitive.lean](Section3.2/Imprimitive.lean) と [Coordinates.lean](Section3.2/Coordinates.lean) は定理27の置換作用と (C), (D) の標準形を扱う。
- [Triangles.lean](Section3.3/Triangles.lean) は注意30の因数分解と V, U, P の作用を検証する。[Hessian.lean](Section3.3/Hessian.lean)、[HessianRelations.lean](Section3.3/HessianRelations.lean)、[HessianOrders.lean](Section3.3/HessianOrders.lean) は C′ から (G) までの生成元、関係式、指数を与える。
- [NormalWeights.lean](Common/NormalWeights.lean)、[NormalReduction.lean](Common/NormalReduction.lean) は補題31と可約正規部分群の扱い。[MonomialDerived.lean](Section3.3/MonomialDerived.lean) と [FourTriangles.lean](Section3.3/FourTriangles.lean) は注意30で省略された対角部分の限定を交換子と固有空間で補う。[HessianLines.lean](Section3.3/HessianLines.lean) で C′ の直線系と共役による移し替えを扱い、[HessianNormalizer.lean](Section3.3/HessianNormalizer.lean) で C′ の正規化群を (G) と同定する。[HessianChain.lean](Section3.3/HessianChain.lean)、[TriangleFixed.lean](Section3.3/TriangleFixed.lean)、[TriangleLift.lean](Section3.3/TriangleLift.lean) が三角形を固定する場合を除き、V と Q を復元する。
- [Simple.lean](Section3.4/Simple.lean)、[SimpleRelations.lean](Section3.4/SimpleRelations.lean)、[SimpleOrders.lean](Section3.4/SimpleOrders.lean) は (H), (I) の行列と剰余類。[Permutations.lean](Section3.4/Permutations.lean) は行列と置換の生成元を対にした部分群の両射影から同型を構成する。[Simplicity.lean](Section3.4/Simplicity.lean) は (I) の商で関係式を調べる。
- [Central.lean](Section3.5/Central.lean)、[CentralOrders.lean](Section3.5/CentralOrders.lean)、[ValentinerRelations.lean](Section3.5/ValentinerRelations.lean)、[Valentiner.lean](Section3.5/Valentiner.lean) は (J)–(L) の生成元と位数。[ProjectiveModels.lean](Section3.5/ProjectiveModels.lean) が各商の同型と単純性（K の場合は `sl3KQuotient_simple`）を示し、特に (L) では6個の剰余類への作用の核を求める。
- [Multipliers.lean](Section3.4/Multipliers.lean) は同時対角化と重複する対角成分。[ElementaryTwo.lean](Section3.5/ElementaryTwo.lean) は商での基本アーベル2群の排除。[PerfectReduction.lean](Common/PerfectReduction.lean) は完全群への帰着。[CentralIndex.lean](Section3.5/CentralIndex.lean) は転送準同型で完全群の商の位数が9の倍数になることを補う。[SmallSimple.lean](Section3.4/SmallSimple.lean) は上記の位数制約を仮定し、Sylow 部分群の個数と剰余類作用から p.48 の60と168へ絞る。[SimpleQuotient.lean](Section3.5/SimpleQuotient.lean) は p.50 の単純商への帰着と、位数の候補を360と504に絞る計算を扱う。
- [HessianNormal.lean](Section3.6/HessianNormal.lean)、[SylowAction.lean](Section3.6/SylowAction.lean)、[SimpleNormalizers.lean](Section3.6/SimpleNormalizers.lean)、[CentralNormalizers.lean](Section3.6/CentralNormalizers.lean)、[ValentinerCosets.lean](Section3.6/ValentinerCosets.lean)、[ValentinerNormalizer.lean](Section3.6/ValentinerNormalizer.lean)、[NormalExtension.lean](Section3.6/NormalExtension.lean) は §3.6 の各正規部分群からの拡大を扱う。可解な原始群を §3.3 に帰着する `sl3PrimitiveSolvable` は [HessianNormal.lean](Section3.6/HessianNormal.lean) に置く。
- [Review.lean](Section3.7/Review.lean) と [PrimitiveModels.lean](Section3.7/PrimitiveModels.lean) は例外群の位数、原始性、p.53 の反例をまとめる。
- [Extensions.lean](Common/Extensions.lean)、[Pair.lean](Common/Pair.lean)、[Cosets.lean](Common/Cosets.lean)、[Triple.lean](Common/Triple.lean) は指数や剰余類を計算する共通補題。

## 原典どおりに書けない箇所と補足

- p.30 の (F) の215は §3.3.2 の216と異なる。生成元から216を証明した。
- 定理27と p.42 の置換作用では核が非自明になり得る。元の群と置換像を区別した。
- p.49 の (I) では ε₇ を exp(2πi/7) とし、分母に −(a+b+c) を用いた。`sl3Den7_sq` でその平方が −7 になることを確認した。行列式1を満たす符号を選び、置換の合成順に合わせて (142)(356) の逆を用いた。
- p.51 の (L) の A₅ は (H) とした。原典の (I) は位数168であり、同ページの306は |A₆| = 360 と一致しない。
- p.52 の (H) の拡大について、`sl3Page52_J` は (J) が (H) を指数3の真の正規部分群として含む原始群であることを証明する。本文の位数の議論はこの拡大を考慮する必要がある。§3.6 では Sylow 部分群の共役性と行列から正規化群を直接計算した。
- p.53 第4項を単独の含意として読むと (E) が反例となる。`sl3ReviewCounterexample` は (E) が原始的で、可約な位数3の正規部分群を持ち、(J)–(L) のどれにも共役でないことを証明する。第4項には第3項に該当しないという条件を加えた。
