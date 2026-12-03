import SL2.SU2.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # 定義5・注意6・例7と命題10（pp. 8–10）

有限部分群の作用で平均したエルミート内積と、その内積を移す行列によるユニタリ化。
標準内積と群平均は第1引数で線形とし、mathlib の内積構造を作るときだけ引数を交換する。
-/

open MatrixGroups Matrix Complex SpecialLinearGroup

set_option quotPrecheck false

noncomputable section

variable (G : Subgroup SL(2, ℂ)) [Fintype G]


notation "⟪"u", "v"⟫" => u ⬝ᵥ star v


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


/-- 原典の標準内積を有限群の作用で平均する。 -/
def avgInner (u v : Fin 2 → ℂ) : ℂ := (Fintype.card G : ℂ)⁻¹ *
  ∑ g : G, ⟪g.val.val *ᵥ u, g.val.val *ᵥ v⟫

notation "⟪"u", "v"⟫_G" => avgInner G u v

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

lemma avgInner_eq_sum (u v : Fin 2 → ℂ) :
    ⟪u, v⟫_G = (Fintype.card G : ℂ)⁻¹ *
      ∑ g : G, ⟪g.val.val *ᵥ u, g.val.val *ᵥ v⟫ := rfl

lemma avgInner_add_right (u v w : Fin 2 → ℂ) :
    ⟪u, v + w⟫_G = ⟪u, v⟫_G + ⟪u, w⟫_G := by
  simp [avgInner, mulVec_add, Finset.sum_add_distrib, mul_add]

lemma avgInner_smul_right (c : ℂ) (u v : Fin 2 → ℂ) :
    ⟪u, c • v⟫_G = star c * ⟪u, v⟫_G := by
  simp [avgInner, mulVec_smul, ← Finset.mul_sum, mul_left_comm]

lemma avgInner_self_eq_zero_iff (u : Fin 2 → ℂ) : ⟪u, u⟫_G = 0 ↔ u = 0 := by
  exact ⟨avgInner_self_eq_zero G, fun h => by simp [h, avgInner]⟩

/-- mathlib の内積は第2引数で線形なので、群平均の引数を交換して渡す。 -/
@[reducible]
def avgInnerCore : InnerProductSpace.Core ℂ (Fin 2 → ℂ) where
  inner := fun u v => ⟪v, u⟫_G
  conj_inner_symm := by
    intro x y
    exact Eq.symm (avgInner_conj_symm G y x)
  re_inner_nonneg := by
    intro x
    exact avgInner_self_nonneg G x
  add_left := by
    intro x y z
    exact avgInner_add_right G z x y
  smul_left := by
    intro x y r
    exact avgInner_smul_right G r y x
  definite := by
    intro x h
    exact avgInner_self_eq_zero G h


/-- 平均内積を標準内積へ移す正則行列は、同じ行列で G の全ての元をユニタリ化する。 -/
theorem conj_mem_SU (g : G) (U : Matrix (Fin 2) (Fin 2) ℂ) (hUinv : IsUnit U.det)
    (hU : ∀ u v, ⟪u, v⟫_G = ⟪(U *ᵥ u), (U *ᵥ v)⟫) : U * g * U⁻¹ ∈ SU 2 := by
  have hp : ∀ u v : Fin 2 → ℂ,
      ⟪U *ᵥ g *ᵥ u, U *ᵥ g *ᵥ v⟫ = ⟪U *ᵥ u, U *ᵥ v⟫ := by
    intro u v
    have h := avgInner_invariant G g u v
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
    rw [det_mul, det_mul, det_nonsing_inv, g.val.property, mul_one, Ring.mul_inverse_cancel _ hUinv]
  exact mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff'.mpr h_unitary, hdet2⟩


/-- 命題10。有限部分群 G に対し、一つの行列 Q を選ぶと、すべての g ∈ G について Q g Q⁻¹ ∈ SU(2) となる。 -/
theorem prop10 (G : Subgroup SL(2, ℂ)) [Finite G] :
    ∃ Q : SL(2, ℂ), ∀ g ∈ G, (Q * g * Q⁻¹).val ∈ SU 2 := by
  let := Fintype.ofFinite G
  -- 平均内積の正規直交基底を取り、その基底での座標を返す行列 P を作る。
  let := (avgInnerCore G).toNormedAddCommGroup
  let := InnerProductSpace.ofCore (avgInnerCore G).toCore
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℂ) (ι := Fin 2) (E := Fin 2 → ℂ)
    (Module.finrank_pi ℂ) (fun i => Pi.single i 1)
  let e := b.toBasis.equivFun
  let P := LinearMap.toMatrix' e.toLinearMap
  have hP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (LinearMap.isUnit_toMatrix'_iff.mpr ((Module.End.isUnit_iff _).mpr e.bijective))
  have h (u v : Fin 2 → ℂ) : avgInner G u v = ⟪P *ᵥ u, P *ᵥ v⟫ := by
    simp only [P, LinearMap.toMatrix'_mulVec]
    -- 正規直交基底で表示すると、平均内積は座標の標準内積に等しい。
    have coords {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (basis : OrthonormalBasis (Fin 2) ℂ E) (x y : E) :
        inner ℂ y x = ⟪basis.toBasis.equivFun x, basis.toBasis.equivFun y⟫ := by
      rw [basis.coe_toBasis_repr]
      exact (basis.repr.inner_map_map y x).symm
    exact coords b u v
  -- スカラー倍で行列式を 1 にしても、共役作用は変わらない。
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq P.det⁻¹ zero_lt_two
  let Q : SL(2, ℂ) := ⟨c • P, by
    rw [Matrix.det_smul, Fintype.card_fin, hc, inv_mul_cancel₀ hP.ne_zero]⟩
  refine ⟨Q, ?_⟩
  intro g hg
  change Q.val * g.val * Q⁻¹.val ∈ SU 2
  have heq : Q.val * g.val = (P * g.val * P⁻¹) * Q.val := by
    change (c • P) * g.val = (P * g.val * P⁻¹) * (c • P)
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_assoc (P * g.val), Matrix.nonsing_inv_mul P hP, mul_one]
  rw [heq, mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one, mul_one]
  exact conj_mem_SU G ⟨g, hg⟩ P hP h

end
