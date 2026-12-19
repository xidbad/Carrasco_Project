# Carrasco 第2章　SL(2, ℂ) の有限部分群

[原典](../text/Carrasco_Project.pdf) の節番号に合わせ、§2.1 を `Section2_1`、§2.2 を `Section2_2` と表す。章全体は [SL2.lean](../SL2.lean) から `import SL2` で読み込める。個別に使う場合は、たとえば `import SL2.Section2_2.OrbitCount` で極の数え上げまでを読み込める。

各ファイルの import は mathlib、共通モジュール、節番号の昇順に並べる。各節からは、共通モジュールを経由する場合も含め、同じ節かそれ以前の節だけを読み込む。

## 定理3　有限部分群の共役分類と同型分類

[Classification.lean](Theorem3/Classification.lean) の **`theorem_3`** は、有限部分群 $G ≤ SL(2, ℂ)$ に対して、$QGQ^{-1}$ が下記5系列のいずれかの標準行列群に等しくなる $Q ∈ SL(2, ℂ)$ の存在を示す。巡回群は $n ≥ 1$、二項二面体群は $n ≥ 2$ とする。型の相互排他性はこの定理の主張に含めていない。

系 **`theorem_3_iso`** は共役写像を $G$ に制限し、$G$ が5系列のいずれかと群同型であることを示す。

```lean
import SL2
#check theorem_3
#check theorem_3_iso
#print axioms theorem_3
#print axioms theorem_3_iso
```

1. [Construction.lean](Section2_2/Construction.lean) の `construction` でユニタリ化し、巡回群と、極が3軌道をなす回転群の全逆像に分ける。
2. [Conjugacy.lean](Theorem3/Conjugacy.lean) の `Binary.cyclic` は巡回群を対角化する。`Binary.pair` は2元とその積のトレースを用いて、今回必要な生成元の同時共役を構成する。
3. [TraceTypes.lean](Theorem3/TraceTypes.lean) で回転の位数からトレースの候補を求め、[AxisGenerators.lean](Theorem3/AxisGenerators.lean) の `Binary.dihedralPair` と `Binary.solidPair` で各型に必要な2元を選ぶ。
4. [Classification.lean](Theorem3/Classification.lean) の `Binary.identify` で標準生成元を含むことと位数の一致から部分群の等式を得る。`Binary.compose` でユニタリ化の共役行列と合成する。

## §2.1　ユニタリ化と二重被覆

| 原典 | ファイルと主な結果 |
|---|---|
| 定義5–8・注意9・命題10 | [SU2Basic.lean](Section2_1/SU2Basic.lean) で SU(2) の行列の形を確認し、[Unitarization.lean](Section2_1/Unitarization.lean) の `prop10` で有限部分群をユニタリ化する。 |
| 定義12・命題13 | [QuaternionBasic.lean](Section2_1/QuaternionBasic.lean) は四元数の基本計算、[Quaternions.lean](Section2_1/Quaternions.lean) は群同型 `SU2_equiv_U` を扱う。 |
| 定義14・定理15 | [ConjugationMatrix.lean](Section2_1/ConjugationMatrix.lean) は共役作用の行列と全射性、[AxisAngle.lean](Section2_1/AxisAngle.lean) は回転軸と角度を扱う。[Rotations.lean](Section2_1/Rotations.lean) で準同型 `hMat` とその核を求める。 |
| 定理15・命題16 | [DoubleCover.lean](Section2_1/DoubleCover.lean) で被覆 `su2ToSO3` を構成する。[Involutions.lean](Section2_1/Involutions.lean) の `consequently` は −I₂ を含む場合の位数公式と、含まない場合の奇数位数・巡回性を示す。 |

## §2.2　有限回転群への帰着

| 手順 | ファイル | 主な結果 |
|---|---|---|
| 1 | [Coordinates.lean](Section2_2/Coordinates.lean) | 座標変換 `F`、3因子分解 `factorization`、座標を (X,Z,Y) の順にしたときの `equivariant` |
| 1 | [CoverSubgroups.lean](Section2_2/CoverSubgroups.lean) | ユニタリ化 `unitarize`、全逆像の位数 `card_lift`、場合分け `reduction` |
| 2 | [SphereAction.lean](Section2_2/SphereAction.lean) | 単位球面への作用、非自明な回転の固定点 `two_poles`、極の有限性 |
| 2 | [OrbitCount.lean](Section2_2/OrbitCount.lean) | 極の数え上げ `count_poles`、軌道数 `orbit_count`、5種類への場合分け `five_types` |
| 2 | [Polyhedra.lean](Section2_2/Polyhedra.lean) | 巡回安定化群 `cyclic_stabilizer`、頂点軌道とその回転群 `vertex_orbits` |
| 3 | [Construction.lean](Section2_2/Construction.lean) | 生成元と共役の持ち上げ `lift_generators`、`lift_conj`、全体の帰着 `construction` |

## §§2.3–2.7　5系列の生成元と位数

各行の右端のファイルを読み込むと、その系列の生成行列と位数の証明も使える。

| 節 | 群 | 位数 | 生成元・位数の計算 | 被覆の像・逆像 |
|---|---|---:|---|---|
| §2.3 | 巡回群 | n | [CyclicRotations.lean](Section2_3/CyclicRotations.lean) | [Cyclic.lean](Section2_3/Cyclic.lean) の `odd_iso`、`Cn_preimage` |
| §2.4 | 二項二面体群 | 4n | [Matrices.lean](Section2_4/Matrices.lean) | [BinaryDihedral.lean](Section2_4/BinaryDihedral.lean) の `BD4n_rotation_iso` |
| §2.5 | 二項四面体群 | 24 | [Matrices.lean](Section2_5/Matrices.lean) | [BinaryTetrahedral.lean](Section2_5/BinaryTetrahedral.lean) の `BT24_rotation_iso`（A₄） |
| §2.6 | 二項八面体群 | 48 | [Matrices.lean](Section2_6/Matrices.lean) | [BinaryOctahedral.lean](Section2_6/BinaryOctahedral.lean) の `BO48_rotation_iso`（S₄） |
| §2.7 | 二項二十面体群 | 120 | [Matrices.lean](Section2_7/Matrices.lean)、[Cosets.lean](Section2_7/Cosets.lean) | [BinaryIcosahedral.lean](Section2_7/BinaryIcosahedral.lean) の `BI120_rotation_iso`（A₅） |

§2.7 の [Representations.lean](Section2_7/Representations.lean) は二元生成と四元数表示を扱う。§2.7.1 の [GoldenRatio.lean](Section2_7/GoldenRatio.lean) では、原典の黄金比を使った生成元との同型 `golden_iso` を示す。

## §2.8　Jordan の数え上げ

1. [Centralizers.lean](Section2_8/Centralizers.lean) で非スカラー元の中心化群と対角部分群の正規化群を調べる。
2. [MaximalAbelian.lean](Section2_8/MaximalAbelian.lean) の `jordan_step3` で、極大可換部分群に共通するスカラー元を一度だけ数える。
3. [Jordan.lean](Section2_8/Jordan.lean) の `jordan_step4` と `jordan_equation` で共役類ごとの式を得る。位数の候補を与える `jordan_orders` は §2.2 の `construction` を使う。

## 共通補題

- [Groups.lean](Common/Groups.lean) は群の記法、[Generators.lean](Common/Generators.lean) は生成行列と有限集合による生成部分群の判定をまとめる。
- [CircleMaps.lean](Common/CircleMaps.lean) は §§2.2–2.3 の回転・対角行列と単位円からの準同型、[UnitaryGenerators.lean](Common/UnitaryGenerators.lean) は SU(2) への持ち上げと像の位数を扱う。
- [TriangleGroups.lean](Common/TriangleGroups.lean) は球面三角群の位数を評価する。[PolyhedralRotations.lean](Common/PolyhedralRotations.lean) は §§2.5–2.7 で使う置換群との比較と頂点軌道の補題をまとめる。

プロジェクト直下で `lake build SL2` を実行すると章全体を検査できる。
