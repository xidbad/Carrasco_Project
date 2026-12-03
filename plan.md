# Carrasco の形式化案内と修正計画

2026-12-03。[原典](text/Carrasco_Project.pdf) §2.1 の準備を経て、§2.3–2.7 で具体的な有限部分群を順に構成する。[SL2.lean](SL2.lean) は `import SL2`、[SL3.lean](SL3.lean) は `import SL3` で読み込める。命題10は `prop10` として証明済みであり、有限部分群全体に共通な共役行列を平均内積の正規直交基底から得る。

## §2.1 の定義・命題とその所在

| 原典 | 実装と到達点 |
|---|---|
| 定義1・注意2（p. 7） | mathlib の `SL(2, ℂ)` と行列のベクトルへの作用を使う。SU、SO、単位四元数群 U の略記は [Common.lean](SL2/Common.lean) にまとめた。 |
| 定理3・補題4（p. 8） | 定理3は後述の5種類による共役分類の目標。分類の網羅性と、補題4の正多面体の双対性は今後の課題。 |
| 定義5・注意6・例7、命題10・注意11（pp. 8–10） | [Unitarization.lean](SL2/SU2/Unitarization.lean)。原典規約の `⟪u, v⟫` と `⟪u, v⟫_G`、平均の有限和と不変性、mathlib 規約の `avgInnerCore` を用意した。`prop10` は内積を移す正則行列を構成し、その行列式を1に正規化して共役像の包含を示す。 |
| 定義8・注意9（p. 9） | [SU2/Basic.lean](SL2/SU2/Basic.lean)。`SU2_subgroup` は SL 内の SU(2)、`remark9` は行列表現、`minusI`・`plusminusI` は SU(2) の −I₂ と部分群 {±I₂}。 |
| 定義12・命題13（pp. 10–12） | [Quaternion/Basic.lean](SL2/Quaternion/Basic.lean) に四元数の基底・積・共役、[SU2/Quaternions.lean](SL2/SU2/Quaternions.lean) に球面との全単射 `SU2_equiv_S₃` と単位四元数群との群同型 `SU2_equiv_U` がある。 |
| 定義14・定理15（pp. 12–14） | [Rotations.lean](SL2/Quaternion/Rotations.lean) で四元数の共役作用 `hMat : U →* SO 3` を扱う。[DoubleCover.lean](SL2/SU2/DoubleCover.lean) で命題13の同型と合成して被覆を定め、全射性、核 {±I₂}、商同型 `SU2_quotient_mulEquiv_SO3` を与える。 |
| 命題16（pp. 14–15） | [Involutions.lean](SL2/SU2/Involutions.lean)。`prop16` は位数2の元が −I₂ であることを示す。p. 14 の命題文では負号が落ちているが、直前の段落と p. 15 の証明が −I₂ を支持する。用いた行列の補題は、行列式1の任意の2次複素行列に適用できる。 |

§2.2 の有限回転群の分類・位数公式は後述の修正計画を参照する。

## §2.3–2.7 の具体的な群

群の定義、群に固有の生成元、その群についての定理は、同じ [SL2/Subgroups](SL2/Subgroups/) フォルダ内の対応するファイルで扱う。

| PDF | 群 | 実装ファイルと主な宣言 |
|---|---|---|
| §2.3（p. 20–） | 巡回群 | [Cyclic.lean](SL2/Subgroups/Cyclic.lean)。SL 内の `cyclicSubgroup`、SU 内の `Section23.Cn`、回転群内の像、四元数表示。定理15の被覆は `Section23.coverMap` からも使える。 |
| §2.4（p. 22–） | 二項二面体群 | [BinaryDihedral.lean](SL2/Subgroups/BinaryDihedral.lean)。`BD₄ₙ_subgroup`、生成元の関係、正規形 `binary_dihedral_mem`、位数 `binary_dihedral_order`。 |
| §2.5（p. 23–） | 二項四面体群 | [BinaryTetrahedral.lean](SL2/Subgroups/BinaryTetrahedral.lean)。生成元 `i, j, B`、部分群 `BT24_subgroup`。 |
| §2.6（p. 25–） | 二項八面体群 | [BinaryOctahedral.lean](SL2/Subgroups/BinaryOctahedral.lean)。生成元 `j, B, C`、部分群 `BO48_subgroup`。 |
| §2.7（p. 27–） | 二項二十面体群 | [BinaryIcosahedral.lean](SL2/Subgroups/BinaryIcosahedral.lean)。生成元 `j, D, E`、部分群 `BI120_subgroup`。 |

複素数の1の根 `ε`、対角行列 `M n`、生成行列 `j`、四面体群と八面体群が共有する `B` は [Generators.lean](SL2/Subgroups/Generators.lean) に置く。たとえば八面体群の位数を進めるときは `BinaryOctahedral.lean` に追記し、別の群でも使う生成行列の関係式は `Generators.lean` にまとめる。SU から SL への自然な埋め込みで、二つの巡回部分群の定義が一致することは `Section23.map_Cn_eq_cyclicSubgroup` で参照できる。

各ファイルは必要な基礎モジュールを直接読み込む。たとえば命題10は `SL2.SU2.Basic` の部分群 `SU2_subgroup` を、命題13は `SL2.SU2.Basic` の行列表現を利用し、命題16は定理15の全射性に依存しない。四元数の座標によるノルムは `Quaternion.norm`、通常のノルムは `‖q‖` で参照できる。原典の内積記法は `SL2.SU2.Unitarization` の import で使える。平均内積 `⟪u, v⟫_G` は、その箇所の変数 `G` に対する `avgInner G u v` を表す。

**検証（Lean・mathlib 4.36.0）**　全体は `lake build` で確認する。たとえば §2.6 だけを確認するときは `lake build SL2.Subgroups.BinaryOctahedral` を使える。`SL2/` のソースに明示的な `sorry` はなく、命題13・定理15・命題16、巡回群の位数と像、二項二面体群の正規形と位数の `#print axioms` はいずれも `propext`、`Classical.choice`、`Quot.sound` のみだった。

## 原典に沿って次に進める証明

### 1. 命題10の共役行列（証明済み）（pp. 8–10）

1. 原典の第1引数が線形な標準内積は $H(u,v)=u_0\overline{v_0}+u_1\overline{v_1}$。左右のスカラー倍、平均内積 $H_G(u,v)=|G|^{-1}\sum_{g\in G}H(gu,gv)$ と `avgInner G u v` の対応、不変性は実装済み。定義5・注意6に合わせて加法性、共役対称性、$H(u,u)=|u_0|^2+|u_1|^2$ とその正定値性を原典の引数順で証明した。任意の出発内積を用いる版に拡張する場合は、和に入れる $H$ を引数にする。[標準内積と平均内積](SL2/SU2/Unitarization.lean#L20)
2. 注意6(1)の加法性の右辺末項は $H(u,w)$ と補う。例7では $u\bar v+v\bar u$ は $(i,1)$ で0になり、第1引数に線形でない。$|u|^2+|v|^2$ も $(1,0)$ で1になる。定義5に合う1次元の例は $u\bar v$。$e=(1,0)$ なら $H(i e,e)=i$、$H(e,i e)=-i$ で、共役を取る引数が区別できる。
3. 平均内積の対角値は各項が非負で、単位元の項が $H(u,u)$ となる。固定した $h\in G$ に対する不変性は $g\mapsto gh$ による和の並べ替えから従う。標準基底をこの平均内積で Gram–Schmidt 正規直交化し、得られた基底を列に持つ行列を $B$ と置くと、$P=B^{-1}$ は $H_G(u,v)=H(Pu,Pv)$ を満たす。p. 10 で基底を「ある $g\in G$ の列または行」とする説明は、この基底構成で補う。
4. この等式を `conj_mem_SU` に渡すと、同じ $P$ で全ての $g\in G$ をユニタリ化できる。$c^2=(\det P)^{-1}$ を満たす複素数で $P$ をスカラー倍すると共役作用は同じで $\det(cP)=1$ となる。この正規化は内積を移す等式を使い終えた後に行う。

**証明した結論（`prop10`）**　有限な `G : Subgroup SL(2, ℂ)` だけを与えて `∃ Q : SL(2, ℂ), ∀ g ∈ G, (Q * g * Q⁻¹).val ∈ SU 2` が得られる。共役像の有限性は `G` から引き継ぐ。注意11の一般次元版はその後に扱う。

### 2. 注意9・命題13・定理15を同じ座標でたどる（pp. 9–14）

- 注意9の標準形と、$M\in SU(2)$ の**同値**を一つの定理にする。既存の正方向 `remark9` に、逆方向の材料 `S₃_mem_SU2` を組み合わせる。同じ第1行 $a,b$ から命題13の4座標と単位四元数 $a+bj$ を読み取れる。[注意9](SL2/SU2/Basic.lean#L45)・[命題13](SL2/SU2/Quaternions.lean)
- 現在の全射性証明は回転行列の列から四元数を復元する。原典 p. 12 の回転標準形に沿う別証明では、任意の $R\in SO(3)$ の単位固定軸 $I$ と、直交平面の正規直交基底 $J,K$ を正の向きに取る。平面の回転角を $\varphi$ とすれば、既存の `frameRotation_represented` が半角の四元数 $q=\cos(\varphi/2)+\sin(\varphi/2)I$ を与える。`hMat_apply_eq_conj` で $hMat(q)$ と $R$ の3基底上の作用を比較する。恒等回転では軸を自由に選べる。標準形の導出には被覆の全射性を仮定しない。[共役作用と回転](SL2/Quaternion/Rotations.lean)

### 3. 命題16から §2.2 の位数公式を得る（pp. 14–20）

- 原典の命題16の成分計算を併記する場合、注意9の $a,b$ で $U^2=I_2$ の左上・右上成分を比較し、$a^2-|b|^2=1$ と $b(a+\bar a)=0$ を得る。前式から $a$ は非零実数、後式から $b=0$。よって $a=\pm1$ で、位数2の仮定が $+1$ を除く。[既存の一般行列の補題](SL2/SU2/Involutions.lean#L11)
- `minusI_mul_minusI` と `minusI ≠ 1` から `orderOf minusI = 2` を得て、命題16を `orderOf A = 2 ↔ A = minusI` の形にする。Cauchy の定理を適用すれば、偶数位数の有限部分群が −I₂ を含むことが従う。
- 被覆 $\pi$ を有限部分群 $H\le SU(2)$ に制限し、第一同型定理から、$-I_2\in H$ なら $|H|=2|\pi(H)|$、それ以外なら $|H|=|\pi(H)|$ を得る。$H=\pi^{-1}(\pi(H))$ の条件は $-I_2\in H$。自明部分群と {±I₂} に同じ公式を適用し、係数1と2の両方を確認する。

### 4. 各群から分類定理へ進む（§2.2–2.8）

- 巡回群では `Section23.map_Cn_eq_cyclicSubgroup` で SL の行列表示を使い、奇数位数の場合には `Section23.map_Cn_eq_Gbar` と `Section23.Cn_mulEquiv_image` で SO の回転表示に移れる。
- 二項二面体群の正規形・位数は $n>0$ の範囲で扱う。$n=0$ では $A_0=I_2$、$j^2=-I_2$ なので生成群は位数4を持つ。$|BD_{4n}|=4n$ の仮定を省略できない理由になる。
- §2.5–2.7 では、それぞれのファイルで生成元から正多面体の回転群への像を同定し、位数24、48、120を証明する。§2.2 の有限回転群の分類、命題10の共役、および被覆の核による位数の分岐を合わせて、定理3の網羅性へ進む。

<details>
<summary>2026-10-02 の旧計画と長期構想（当時のファイル構成）</summary>

以下は以前の計画の記録。現在のビルド対象、証明状況、修正順は上のレビューを参照する。

## Formalization Plan: Finite Subgroups of SL(2, C) and SL(3, C)

Based on the 68-page paper "Finite Subgroups of SL(2, C) and SL(3, C)"
by Javier Carrasco Serrano (Warwick, 2014), supervised by Miles Reid.

## Current Status

| File | Content | Status |
|------|---------|--------|
| `SL/Basic.lean` | Cyclic, binary dihedral, BT24, BO48, BI120, SU2 subgroup defs | Compiles OK, included in `lake build` |
| `subgroups.lean` | **Duplicate of `SL/Basic.lean`** (byte-identical) | Orphan — not built |
| `equiv.lean` | Average inner product, SU2 ≃ S³, SU2 ≃* U, quaternions | Compiles OK but orphan — not built |
| `rotation.lean` | SU(2) → SO(3) cover, quaternion axis-angle, frame | 2 `sorry`s remain; orphan — not built |
| `theorem15.lean` | Complete proof of Theorem 15 (SU2 → SO3 cover, `hMat`, `hMat_ker`, `prop16`) | Compiles OK but orphan — not built |
| `Main.lean` | Stub (`Hello!`) | Builds |

**Key findings (2026-10-02):**

1. `lake build` は `Main.lean` / `SL.lean` / `SL/Basic.lean` しかビルドしない。ルートの `equiv.lean` / `rotation.lean` / `subgroups.lean` / `theorem15.lean` はライブラリに組み込まれておらず、破損しても検出されない。
2. `subgroups.lean` は `SL/Basic.lean` と完全に同一の重複ファイル。
3. `rotation.lean` の `pre15` / `theorem_15` の 2 つの `sorry` は、`theorem15.lean` 内で既に `hMat_ker`・`theorem_15` として証明済み。宣言名もほぼ衝突するため、そのまま併存できない。
4. `equiv.lean` / `rotation.lean` / `theorem15.lean` は `abbrev SU` / `abbrev SO` / `abbrev U` などの共通定義を三重に定義している → 単一モジュールに統合しないと同一ビルドに入れられない。
5. `Main.lean` がスタブのまま。
6. 本ファイルの Phase 1 の記述（rotation.lean に sorry が残る）は実情とずれている。

---

## 修正計画 (2026-10-02)

### M1. 重複・旧版ファイルの整理
- `subgroups.lean` を削除（`SL/Basic.lean` と同一のため、必要なら git 履歴から参照可能）。
- `rotation.lean` を削除し、`theorem15.lean` の完成版を正規実装とする（`pre15` / `theorem_15` / `theorem15` は `theorem15.lean` が既に証明済み）。

### M2. モジュール構成の正規化
- `equiv.lean` → `SL/Equiv.lean`、`theorem15.lean` → `SL/Theorem15.lean` に移動し、`SL.lean` から import する。
- 重複する共通定義（`abbrev SU`, `SO`, `U`, `plusminusI`, `PureImaginary`, `r_q`, `h` 等）を `SL/Common.lean`（仮）に集約し、各モジュールはそこから import する。
- `lake build` が全ファイルを対象とすることを確認する（`lake build` のジョブリストに `SL.Equiv` 等が現れること）。

### M3. Main.lean の実装
- 全ライブラリモジュールを import し、簡単な確認用エントリにする（例: 定理名の一覧表示、`SL.Basic` の群のカーディナリティ確認など）。

### M4. plan.md の実情への更新
- Current Status 表を上記 Findings の通り更新済み（本コミットで反映）。
- Phase 1 を「`theorem15.lean` により実質完了（`hMat_ker`, `theorem_15`, `theorem15`, `prop16` が成立）」に書き換え。残作業は M1/M2 の移設のみと明記。

### M5. 品質ゲート
- ルートに放置された `.lean` ファイルを残さない運用にする（`SL/` 配下に統一）。
- PR 時は `lake build` 成功＋`sorry` ゼロ（Phase 1 目標）を確認。必要に応じて CI (`lake build`) を GitHub Actions に追加。

---

## Phase 1: Fill `sorry`s in `rotation.lean` — 実質完了

> **更新 (2026-10-02)**: `theorem15.lean` が完成しており、`pre15`（`hMat_ker`, `hMat_surjective`）・`theorem_15`・`theorem15`・`prop16` が `sorry` なしで証明されている。`rotation.lean` の 2 つの `sorry` はもう埋める必要はなく、ファイルごと削除して `theorem15.lean` を正規版とする方針（M1/M2 参照）。

- `pre15`: `∃ h : U →* SO 3, Function.Surjective h ∧ h.ker = {±1}` ✅ （`theorem15.lean`: `⟨hMat, hMat_surjective, hMat_ker⟩`）
- `theorem_15`: `∃ π : SU 2 →* SO 3, Function.Surjective π ∧ π.ker = {±I}` ✅ （`theorem15.lean` 946行目）
- `theorem15`: Under normality of `{±I}`, prove `SU 2 ⧸ {±I} ≃* SO 3` ✅

残作業: `rotation.lean` の削除と `SL/Theorem15.lean` への移設（M1/M2）。

---

## Phase 2: Properties of each finite subgroup

**Goal**: Prove structural theorems for all binary polyhedral groups.

- Prove **order** of each group (BD4n: 4n, BT24: 24, BO48: 48, BI120: 120)
- Prove **inclusion relations** (BT24 ⊂ BO48, BT24 ⊂ BI120, etc.)
- Formalize the **center** Z(G), **subgroup lattice** for each class
- Prove **any finite subgroup G ≤ SL(2,ℂ) is conjugate to a subgroup of SU(2)**
  - Use `avgInner` to construct a G-invariant Hermitian form (already in `equiv.lean`)
  - Extract a conjugating matrix `U` (already partially in `conj_mem_SU`)

---

## Phase 3: Jordan's Classification (Theorem 3 — PDF Section 2.8)

**Goal**: Formalize the complete classification of finite subgroups of SL(2,ℂ).

- Statement: Every finite subgroup G ≤ SL(2,ℂ) is conjugate to one of:
  - Cyclic group Z/nZ
  - Binary dihedral group BD4n
  - Binary tetrahedral group BT24
  - Binary octahedral group BO48
  - Binary icosahedral group BI120
- Prove **uniqueness up to conjugacy** (no overlaps between classes)
- Establish **correspondence with ADE Dynkin diagrams** (McKay correspondence)
  - Link each group to its ADE type (Aₙ, Dₙ, E₆, E₇, E₈)

---

## Phase 4: Finite subgroups of SL(3, C) (PDF Chapter 3)

**Goal**: Formalize Jordan's classification for n=3, following Blichfeldt–Miller–Blichfeldt–Dickson.

- **Intransitive groups**:
  - (A) Diagonal Abelian groups
  - (B) Groups from finite subgroups of GL(2,ℂ)
- **Imprimitive groups**:
  - (C) Groups generated by (A) and a permutation
  - (D) Groups generated by (C) and a permutation
- **Primitive groups with normal imprimitive subgroups**:
  - (E) Group of order 108
  - (F) Group of order 216
  - (G) Hessian group of order 648
  - (H) Simple group of order 60 (≃ PSL(2,11))
  - (I) Simple group of order 168 (≃ PSL(2,7))
- **Primitive groups with normal intransitive subgroups**:
  - (J) Group of order 180, (K) order 504, (L) order 1080
- **Simple primitive subgroups** and complete classification review

---

## Phase 5: Applications to Algebraic Geometry (PDF Chapter 4)

**Goal**: Formalize connections to invariants, singularities, and McKay correspondence.

- **Invariants**:
  - Relative invariants of finite subgroups of SL(2,ℂ)
  - Absolute invariants of finite subgroups of SL(3,ℂ)
- **Du Val singularities, Dynkin diagrams, and McKay correspondence**
  - Bijection between finite subgroups of SL(2,ℂ) and quotient singularities ℂ²/G
  - ADE Dynkin diagrams as resolution diagrams for Du Val singularities
  - McKay graphs ↔ irreducible representations ↔ exceptional locus
- **Further work** (optional): Extension of McKay to higher dimensions

---

## Technical Notes

### Dependencies
- `mathlib` is the sole external dependency (already configured in `lakefile.toml`)
- Quaternions (`Quaternion ℝ`), SU(2), SO(3), SL(2,ℂ) are all in mathlib

### Architecture
- Existing files can be extended in-place or split into new modules:
  - `groups/Basic.lean` — cyclic, BD, BT24, BO48, BI120
  - `groups/properties.lean` — orders, centers, subgroup relations
  - `groups/classification.lean` — Jordan's classification theorem
  - `SL3/groups.lean` — SL(3,C) finite subgroups
  - `application/invariants.lean` — invariant theory
  - `application/mckay.lean` — McKay correspondence

### Notation Mapping (from paper)

| Paper notation | Lean/mathlib |
|---------------|---------------|
| SL(n, F) | `SL(n, F)` (from mathlib) |
| SU(n) | `specialUnitaryGroup (Fin n) ℂ` |
| SO(n) | `specialOrthogonalGroup (Fin n) ℝ` |
| U → SU(2) ≃* U | `SU2_equiv_U` (already in `equiv.lean`) |
| SU(2) → SO(3) cover | `theorem_15` (in `rotation.lean`, `sorry`) |
| ℍ[ℝ], unit quaternions | `Quaternion ℝ`, `unitary ℍ[ℝ]` |
| |G| (order) | `Nat.card G` or `Fintype.card G` |
| ⟨g⟩ (cyclic group) | `Subgroup.zpowers g` |

---

## Estimated Scope

| Phase | Files to add/modify | Approx. effort |
|-------|---------------------|----------------|
| Phase 1 | `rotation.lean` | 2 `sorry`s, ~100 lines |
| Phase 2 | `SL/Basic.lean`, new file | ~300 lines |
| Phase 3 | New file `groups/classification.lean` | ~400 lines |
| Phase 4 | New file `SL3/groups.lean` | ~600 lines |
| Phase 5 | 2 new files, 1 existing | ~300 lines |

**Total estimated**: ~1,700 lines of Lean across 4–5 new files.

</details>
