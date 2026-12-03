import SL2.SU2.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Basic.Complex.BigOperators

/-! # 定義5・注意6・例7と命題10（pp. 8–10）

有限部分群の作用で平均したエルミート内積と、その内積を移す行列によるユニタリ化。
原典の第1引数が線形な規約では `Carrasco.standardInner` と `Carrasco.averageInner` を使う。
既存の `avgInner` とスコープ `CarrascoInner` の記法は mathlib の第2引数が線形な規約に従う。
-/

open MatrixGroups Matrix Complex SpecialLinearGroup

set_option quotPrecheck false

noncomputable section

variable (G : Subgroup SL(2, ℂ)) [Fintype G]


scoped[CarrascoInner] notation "⟪"u", "v"⟫" => star u ⬝ᵥ v  -- 標準内積

open scoped CarrascoInner

/- `Proposition10` -/
/-- `G`-平均エルミート内積 : `⟪u, v⟫_G = (1/|G|) ∑_{g ∈ G} ⟪g u, g v⟫`
g : G → g.val : SL(2, ℂ) → g.val.val (↑↑g) : Matrix (Fin 2) (Fin 2) ℂ -/
def avgInner (u v : Fin 2 → ℂ) : ℂ := (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ⟪g *ᵥ u, g.val.val *ᵥ v⟫
/- 2段階以上の型変換は .val の方がいい(Coercion は変換先を指定しない, .val は具体的な射影変換)
  今回は gu に期待される型は未確定だが, gv は gu と同じ型にしないといけない縛りがあるため,
  gv にのみ具体的な型変換が必要とされる → 実際には ⟪g.val.val *ᵥ u, g.val.val *ᵥ v⟫ となっている
  一度定義すれば以降の型変換は自動でやってくれる -/

scoped[CarrascoInner] notation "⟪"u", "v"⟫_G" => avgInner G u v

-- 第一引数の加法性
lemma avgInner_add_left (u v w : Fin 2 → ℂ) : ⟪u + v, w⟫_G = ⟪u, w⟫_G + ⟪v, w⟫_G := by
  simp [avgInner, mulVec_add, Finset.sum_add_distrib]; ring

-- 第一引数のスカラー同次性
lemma avgInner_smul_left (c : ℂ) (u v : Fin 2 → ℂ) :
    ⟪c • u, v⟫_G = (starRingEnd ℂ) c * ⟪u, v⟫_G := by
  simp [avgInner, mulVec_smul, Finset.mul_sum _ _ _, mul_left_comm]

-- 共役対称性
lemma avgInner_conj_symm (u v : Fin 2 → ℂ) : ⟪u, v⟫_G = (starRingEnd ℂ) (⟪v, u⟫_G) := by
  simp [avgInner, mul_comm]

-- 非負性
lemma avgInner_self_nonneg (u : Fin 2 → ℂ) : 0 ≤ (⟪u, u⟫_G).re := by
  simp_all [avgInner]
  apply mul_nonneg
  · exact inv_nonneg.2 (Nat.cast_nonneg _)
  · apply Finset.sum_nonneg
    intro g gmem
    apply add_nonneg
    · apply add_nonneg
      · apply mul_self_nonneg
      · apply mul_self_nonneg
    · apply add_nonneg
      · apply mul_self_nonneg
      · apply mul_self_nonneg


-- 正定値性
lemma avgInner_self_eq_zero {u : Fin 2 → ℂ} (h : ⟪u, u⟫_G = 0) : u = 0 := by
  contrapose! h
  refine' ne_of_apply_ne Complex.re _
  simp [avgInner]
  refine' ne_of_gt (lt_of_lt_of_le _ (Finset.single_le_sum (fun x _ => _) (Finset.mem_univ 1)))
  · simp
    exact not_le.mp fun h' => h <| by ext i; fin_cases i <;> norm_num [Complex.ext_iff] <;> constructor <;> nlinarith
  · nlinarith


-- G-不変性(ユニタリ性)
theorem avgInner_invariant (g : G) (u v : Fin 2 → ℂ) : ⟪g *ᵥ u, g *ᵥ v⟫_G = ⟪u, v⟫_G := by
  simp only [avgInner]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight g)]
  simp [mulVec_mulVec, dotProduct_comm]

namespace Carrasco

/-- 原典の規約による標準エルミート内積 `∑ i, u i * conj (v i)`。 -/
def standardInner (u v : Fin 2 → ℂ) : ℂ := u ⬝ᵥ star v

lemma standardInner_smul_left (c : ℂ) (u v : Fin 2 → ℂ) :
    standardInner (c • u) v = c * standardInner u v := by
  simp [standardInner, smul_dotProduct]

lemma standardInner_smul_right (c : ℂ) (u v : Fin 2 → ℂ) :
    standardInner u (c • v) = star c * standardInner u v := by
  simp [standardInner, dotProduct, Fin.sum_univ_two, mul_left_comm, mul_add]

lemma standardInner_add_left (u v w : Fin 2 → ℂ) :
    standardInner (u + v) w = standardInner u w + standardInner v w := by
  simp [standardInner, add_dotProduct]

lemma standardInner_add_right (u v w : Fin 2 → ℂ) :
    standardInner u (v + w) = standardInner u v + standardInner u w := by
  simp [standardInner, dotProduct_add]

lemma standardInner_conj_symm (u v : Fin 2 → ℂ) :
    standardInner u v = star (standardInner v u) := by
  simp [standardInner, mul_comm]

lemma standardInner_self (u : Fin 2 → ℂ) :
    standardInner u u = ((normSq (u 0) + normSq (u 1) : ℝ) : ℂ) := by
  simp [standardInner, dotProduct, Fin.sum_univ_two, Complex.mul_conj]

lemma standardInner_self_nonneg (u : Fin 2 → ℂ) : 0 ≤ (standardInner u u).re := by
  rw [standardInner_self, Complex.ofReal_re]
  exact add_nonneg (normSq_nonneg _) (normSq_nonneg _)

lemma standardInner_self_eq_zero_iff (u : Fin 2 → ℂ) : standardInner u u = 0 ↔ u = 0 := by
  rw [standardInner_self, Complex.ofReal_eq_zero, add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _)]
  simp only [normSq_eq_zero]
  exact ⟨fun ⟨h₀, h₁⟩ => funext fun i => by fin_cases i <;> assumption,
    fun h => by simp [h]⟩

/-- 命題10で出発内積を標準内積に選んだ場合の群平均。 -/
def averageInner (u v : Fin 2 → ℂ) : ℂ := (Fintype.card G : ℂ)⁻¹ *
  ∑ g : G, standardInner (g.val.val *ᵥ u) (g.val.val *ᵥ v)

lemma averageInner_eq_sum (u v : Fin 2 → ℂ) :
    averageInner G u v = (Fintype.card G : ℂ)⁻¹ *
      ∑ g : G, standardInner (g.val.val *ᵥ u) (g.val.val *ᵥ v) := rfl

lemma averageInner_eq_avgInner (u v : Fin 2 → ℂ) :
    averageInner G u v = avgInner G v u := by
  simp only [averageInner, avgInner, standardInner, dotProduct_comm (star _)]

lemma averageInner_add_left (u v w : Fin 2 → ℂ) :
    averageInner G (u + v) w = averageInner G u w + averageInner G v w := by
  simp [averageInner, mulVec_add, standardInner_add_left, Finset.sum_add_distrib, mul_add]

lemma averageInner_smul_left (c : ℂ) (u v : Fin 2 → ℂ) :
    averageInner G (c • u) v = c * averageInner G u v := by
  simp [averageInner, mulVec_smul, standardInner_smul_left, ← Finset.mul_sum, mul_left_comm]

lemma averageInner_conj_symm (u v : Fin 2 → ℂ) :
    averageInner G u v = star (averageInner G v u) := by
  simpa only [averageInner_eq_avgInner, Complex.star_def] using avgInner_conj_symm G v u

lemma averageInner_add_right (u v w : Fin 2 → ℂ) :
    averageInner G u (v + w) = averageInner G u v + averageInner G u w := by
  simpa only [averageInner_eq_avgInner] using avgInner_add_left G v w u

lemma averageInner_smul_right (c : ℂ) (u v : Fin 2 → ℂ) :
    averageInner G u (c • v) = star c * averageInner G u v := by
  simpa only [averageInner_eq_avgInner, Complex.star_def] using avgInner_smul_left G c v u

lemma averageInner_self_nonneg (u : Fin 2 → ℂ) : 0 ≤ (averageInner G u u).re := by
  simpa only [averageInner_eq_avgInner] using avgInner_self_nonneg G u

lemma averageInner_self_eq_zero_iff (u : Fin 2 → ℂ) : averageInner G u u = 0 ↔ u = 0 := by
  constructor
  · rw [averageInner_eq_avgInner]
    exact avgInner_self_eq_zero G
  · rintro rfl
    simp [averageInner, standardInner]

lemma averageInner_invariant (g : G) (u v : Fin 2 → ℂ) :
    averageInner G (g.val.val *ᵥ u) (g.val.val *ᵥ v) = averageInner G u v := by
  simpa only [averageInner_eq_avgInner] using avgInner_invariant G g v u

end Carrasco

-- 平均内積が内積の公理を満たす
@[reducible]
def avgInnerCore : InnerProductSpace.Core ℂ (Fin 2 → ℂ) where
  inner := avgInner G
  conj_inner_symm := by
    intro x y
    exact Eq.symm (avgInner_conj_symm G x y)
  re_inner_nonneg := by
    intro x
    exact avgInner_self_nonneg G x
  add_left := by
    intro x y z
    exact avgInner_add_left G x y z
  smul_left := by
    intro x y r
    exact avgInner_smul_left G r x y
  definite := by
    intro x h
    exact avgInner_self_eq_zero G h


/- ⟪,⟫_G における正規直交基底 v₁, v₂ としたとき, Uv₁ = e₁, Uv₂ = e₂ となるように `U` を取る。
　　平均内積から標準内積へ変換する基底変換行列 -/
-- g ∈ G ⊆ SL(2, ℂ), U ∈ M₂(ℂ) : 正則, ⟪gu, gv⟫_G = ⟪u, v⟫_G, ⟪u, v⟫_G = ⟪Uu, Uv⟫, det g = 1
theorem conj_mem_SU (g : G) (U : Matrix (Fin 2) (Fin 2) ℂ) (hUinv : IsUnit U.det)
    (hg : ∀ u v, ⟪g *ᵥ u, g *ᵥ v⟫_G = ⟪u, v⟫_G)
    (hU : ∀ u v, ⟪u, v⟫_G = ⟪(U *ᵥ u), (U *ᵥ v)⟫)
    (hdet : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1) : U * g * U⁻¹ ∈ SU 2 := by
  -- ⟪u, v⟫ = star u * v = star (u 0) * v 0 + star (u 1) * v 1
  have hp : ∀ u v : Fin 2 → ℂ,
      ⟪U *ᵥ g *ᵥ u, U *ᵥ g *ᵥ v⟫ = ⟪U *ᵥ u, U *ᵥ v⟫ := by
    intro u v
    have h := hg u v
    rw [hU, hU u v] at h
    exact h
  -- Step 1: 共役 `C = U g U⁻¹` がユニタリであること。
  have h_unitary : (U * ↑↑g * U⁻¹)ᴴ * (U * ↑↑g * U⁻¹) = 1 := by
    have hu : ∀ x y : Fin 2 → ℂ,
        ⟪x, ((U * ↑↑g * U⁻¹)ᴴ * (U * ↑↑g * U⁻¹)) *ᵥ y⟫ = ⟪x, y⟫ := by
      intro x y
      have h1 : ⟪(U * ↑↑g * U⁻¹) *ᵥ x, (U * ↑↑g * U⁻¹) *ᵥ y⟫ = ⟪x, y⟫ := by  -- ⟪C x, C y⟫ = ⟪x, y⟫
        convert hp (U⁻¹ *ᵥ x) (U⁻¹ *ᵥ y) using 1 <;>
        simp [mulVec_mulVec, mul_assoc, mul_nonsing_inv U hUinv]
      rw [← h1]
      simp [dotProduct_mulVec, star_mulVec, vecMul_vecMul]  -- v · (A *ᵥ w) = (v ᵥ* A) · w
    ext i j
    specialize hu (Pi.single i 1) (Pi.single j 1)  -- 標準基底 e_i, e_j を代入する。ij成分だけ取り出せる
    fin_cases i <;> fin_cases j <;> simp_all  -- i, j = 0, 1 の場合をそれぞれ計算する. (Cᴴ*C)ᵢⱼ = Iᵢⱼ
  -- Step 2: 行列式が `1` であること。
  have hdet2 : (U * g * U⁻¹).det = 1 := by
    rw [det_mul, det_mul, det_nonsing_inv, hdet, mul_one, Ring.mul_inverse_cancel _ hUinv]
  exact mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff'.mpr h_unitary, hdet2⟩

/-- 平均内積を標準内積へ移す正則行列は、同じ行列で G の全ての元をユニタリ化する。 -/
theorem Carrasco.conj_mem_SU_of_averageInner
    (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : IsUnit P.det)
    (h : ∀ u v, Carrasco.averageInner G u v =
      Carrasco.standardInner (P *ᵥ u) (P *ᵥ v)) (g : G) :
    P * g.val.val * P⁻¹ ∈ SU 2 := by
  apply conj_mem_SU G g P hP (avgInner_invariant G g) _ g.val.property
  intro u v
  simpa only [Carrasco.averageInner_eq_avgInner, Carrasco.standardInner,
    dotProduct_comm (P *ᵥ v)] using h v u

end
