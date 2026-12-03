import SL2.Common
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs

/-! # 定義5・注意6・例7と命題10（pp. 8–10）

有限部分群の作用で平均したエルミート内積と、その内積を移す行列によるユニタリ化。
標準内積と群平均は第1引数で線形とし、mathlib の内積構造を作るときだけ引数を交換する。
-/

open MatrixGroups Matrix Complex SpecialLinearGroup

set_option quotPrecheck false

noncomputable section

variable (G : Subgroup SL(2, ℂ)) [Fintype G]


scoped[CarrascoInner] notation "⟪"u", "v"⟫" => u ⬝ᵥ star v

open scoped CarrascoInner

namespace Carrasco

lemma standardInner_smul_left (c : ℂ) (u v : Fin 2 → ℂ) :
    ⟪c • u, v⟫ = c * ⟪u, v⟫ := by
  simp [smul_dotProduct]

lemma standardInner_smul_right (c : ℂ) (u v : Fin 2 → ℂ) :
    ⟪u, c • v⟫ = star c * ⟪u, v⟫ := by
  simp [dotProduct, Fin.sum_univ_two, mul_left_comm, mul_add]

lemma standardInner_add_left (u v w : Fin 2 → ℂ) :
    ⟪u + v, w⟫ = ⟪u, w⟫ + ⟪v, w⟫ := by
  simp [add_dotProduct]

lemma standardInner_add_right (u v w : Fin 2 → ℂ) :
    ⟪u, v + w⟫ = ⟪u, v⟫ + ⟪u, w⟫ := by
  simp [dotProduct_add]

lemma standardInner_conj_symm (u v : Fin 2 → ℂ) :
    ⟪u, v⟫ = star (⟪v, u⟫) := by
  simp [mul_comm]

lemma standardInner_self (u : Fin 2 → ℂ) :
    ⟪u, u⟫ = ((normSq (u 0) + normSq (u 1) : ℝ) : ℂ) := by
  simp [dotProduct, Fin.sum_univ_two, Complex.mul_conj]

lemma standardInner_self_nonneg (u : Fin 2 → ℂ) : 0 ≤ (⟪u, u⟫).re := by
  rw [standardInner_self, Complex.ofReal_re]
  exact add_nonneg (normSq_nonneg _) (normSq_nonneg _)

lemma standardInner_self_eq_zero_iff (u : Fin 2 → ℂ) : ⟪u, u⟫ = 0 ↔ u = 0 := by
  rw [standardInner_self, Complex.ofReal_eq_zero, add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _)]
  simp only [normSq_eq_zero]
  exact ⟨fun ⟨h₀, h₁⟩ => funext fun i => by fin_cases i <;> assumption,
    fun h => by simp [h]⟩

end Carrasco

/-- 原典の標準内積を有限群の作用で平均する。 -/
def avgInner (u v : Fin 2 → ℂ) : ℂ := (Fintype.card G : ℂ)⁻¹ *
  ∑ g : G, ⟪g.val.val *ᵥ u, g.val.val *ᵥ v⟫

scoped[CarrascoInner] notation "⟪"u", "v"⟫_G" => avgInner G u v

-- 第一引数の加法性
lemma avgInner_add_left (u v w : Fin 2 → ℂ) : ⟪u + v, w⟫_G = ⟪u, w⟫_G + ⟪v, w⟫_G := by
  simp [avgInner, mulVec_add, Finset.sum_add_distrib]; ring

-- 第一引数のスカラー同次性
lemma avgInner_smul_left (c : ℂ) (u v : Fin 2 → ℂ) :
    ⟪c • u, v⟫_G = c * ⟪u, v⟫_G := by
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
  simp [mulVec_mulVec]

namespace Carrasco

/-- 命題10の群平均。 -/
abbrev averageInner := avgInner G

lemma averageInner_eq_sum (u v : Fin 2 → ℂ) :
    averageInner G u v = (Fintype.card G : ℂ)⁻¹ *
      ∑ g : G, ⟪g.val.val *ᵥ u, g.val.val *ᵥ v⟫ := rfl

lemma averageInner_eq_avgInner (u v : Fin 2 → ℂ) :
    averageInner G u v = avgInner G u v := rfl

alias averageInner_add_left := avgInner_add_left
alias averageInner_smul_left := avgInner_smul_left
alias averageInner_conj_symm := avgInner_conj_symm

lemma averageInner_add_right (u v w : Fin 2 → ℂ) :
    averageInner G u (v + w) = averageInner G u v + averageInner G u w := by
  simp [averageInner, avgInner, mulVec_add, Finset.sum_add_distrib, mul_add]

lemma averageInner_smul_right (c : ℂ) (u v : Fin 2 → ℂ) :
    averageInner G u (c • v) = star c * averageInner G u v := by
  simp [averageInner, avgInner, mulVec_smul, ← Finset.mul_sum, mul_left_comm]

alias averageInner_self_nonneg := avgInner_self_nonneg

lemma averageInner_self_eq_zero_iff (u : Fin 2 → ℂ) : averageInner G u u = 0 ↔ u = 0 := by
  exact ⟨avgInner_self_eq_zero G, fun h => by simp [h, averageInner, avgInner]⟩

alias averageInner_invariant := avgInner_invariant

end Carrasco

/-- mathlib の内積は第2引数で線形なので、群平均の引数を交換して渡す。 -/
@[reducible]
def avgInnerCore : InnerProductSpace.Core ℂ (Fin 2 → ℂ) where
  inner := fun u v => avgInner G v u
  conj_inner_symm := by
    intro x y
    exact Eq.symm (avgInner_conj_symm G y x)
  re_inner_nonneg := by
    intro x
    exact avgInner_self_nonneg G x
  add_left := by
    intro x y z
    exact Carrasco.averageInner_add_right G z x y
  smul_left := by
    intro x y r
    exact Carrasco.averageInner_smul_right G r y x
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
  have hp : ∀ u v : Fin 2 → ℂ,
      ⟪U *ᵥ g *ᵥ u, U *ᵥ g *ᵥ v⟫ = ⟪U *ᵥ u, U *ᵥ v⟫ := by
    intro u v
    have h := hg u v
    rw [hU, hU u v] at h
    exact h
  -- Step 1: 共役 `C = U g U⁻¹` がユニタリであること。
  have h_unitary : (U * ↑↑g * U⁻¹)ᴴ * (U * ↑↑g * U⁻¹) = 1 := by
    have hu : ∀ x y : Fin 2 → ℂ,
        ⟪((U * ↑↑g * U⁻¹)ᴴ * (U * ↑↑g * U⁻¹)) *ᵥ y, x⟫ = ⟪y, x⟫ := by
      intro x y
      have h1 : ⟪(U * ↑↑g * U⁻¹) *ᵥ y, (U * ↑↑g * U⁻¹) *ᵥ x⟫ = ⟪y, x⟫ := by
        convert hp (U⁻¹ *ᵥ y) (U⁻¹ *ᵥ x) using 1 <;>
        simp [mulVec_mulVec, mul_assoc, mul_nonsing_inv U hUinv]
      rw [← h1]
      simp only [dotProduct_comm _ (star _)]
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
      ⟪P *ᵥ u, P *ᵥ v⟫) (g : G) :
    P * g.val.val * P⁻¹ ∈ SU 2 := by
  exact conj_mem_SU G g P hP (avgInner_invariant G g) h g.val.property

end
