-- §2.1 ユニタリ化、四元数、SU(2) から SO(3) への二重被覆
import SL2.Section2_1.Unitarization
import SL2.Section2_1.Involutions

-- §2.2 座標変換、軌道、部分群の持ち上げ
import SL2.Section2_2.Construction

-- §§2.3–2.7 有限部分群の5系列
import SL2.Section2_3.Cyclic
import SL2.Section2_4.BinaryDihedral
import SL2.Section2_5.BinaryTetrahedral
import SL2.Section2_6.BinaryOctahedral
import SL2.Section2_7.BinaryIcosahedral

-- §2.8 Jordan の分類
import SL2.Section2_8.Jordan

-- 定理3　有限部分群の共役分類
import SL2.Theorem3.Classification

/-! # Carrasco 第2章　SL(2, ℂ) の有限部分群

* 定理3　`theorem_3`（5系列への共役分類）、`theorem_3_iso`（群同型による分類）
* §2.1　`prop10`、`theorem_15`、`prop16`、`consequently`
* §2.2　`five_types`、`vertex_orbits`、`construction`
* §§2.3–2.7　`Cn_preimage`、`BD4n_rotation_iso`、`BT24_rotation_iso`、
  `BO48_rotation_iso`、`BI120_rotation_iso`
* §2.8　`jordan_equation`、`jordan_orders`

各節のファイルと共通補題の配置は SL2/README.md を参照。
-/
