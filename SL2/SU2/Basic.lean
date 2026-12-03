import SL2.Common
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.LinearCombination

/-! # 定義8・注意9（p. 9）

`SU(2)` の `SL(2, ℂ)` 内の実現、行列の標準形、および部分群 `{±I₂}`。
-/

open MatrixGroups Matrix Complex SpecialLinearGroup

noncomputable section

def SU2_subgroup : Subgroup SL(2, ℂ) where
  carrier := {M : SL(2, ℂ) | M.val ∈ SU 2}  -- SU(2) の行列を SL(2, ℂ) の部分集合として定義

  one_mem' := by  -- 単位元が含まれること
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_one, one_mem]

  mul_mem' := by  -- 乗法に関して閉じていること
    intro A B HA HB
    rw [SU, Set.mem_ofPred_eq] at *
    -- rw [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul]
    exact mul_mem HA HB

  inv_mem' := by  -- 逆元に関して閉じていること
    intro A HA
    constructor
    · rcases HA with ⟨hA_unitary, hA_det⟩
      have := hA_unitary
      simp only [SetLike.mem_coe] at *
      rw [mem_unitaryGroup_iff] at hA_unitary
      -- apply inv_eq_right_inv at hA_unitary
      apply_fun (λ x => A⁻¹.val * x) at hA_unitary
      rw [mul_one, ← mul_assoc, ← coe_mul, inv_mul_cancel, coe_one, one_mul] at hA_unitary
      -- rw [coe_inv'] at hA_unitary
      rw [← hA_unitary, Unitary.star_mem_iff]
      exact this
    · exact A⁻¹.prop

/-- `SU2_subgroup` の旧名。 -/
def SU2_subgroup' : Subgroup SL(2, ℂ) := SU2_subgroup

theorem remark9 (M : SU 2) :
    ∃ a b : ℂ, M.val = !![a, b; -(star b), star a] ∧ ‖a‖^2 + ‖b‖^2 = 1 := by
  obtain ⟨hU, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp M.2
  have h1 : M.val * star M.val = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h2 : star M.val * M.val = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  -- det = 1 かつユニタリなので adjugate = star
  have hadj : M.val.adjugate = star M.val := by
    have := Matrix.inv_eq_left_inv h2
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul] at this
    exact this
  rw [Matrix.adjugate_fin_two] at hadj
  have hc : M.val 1 0 = -star (M.val 0 1) := by
    have := congr_fun (congr_fun hadj 1) 0
    simp [Matrix.star_apply] at this
    exact neg_eq_iff_eq_neg.mp this
  have hd : M.val 1 1 = star (M.val 0 0) := by
    have := congr_fun (congr_fun hadj 0) 0
    simp [Matrix.star_apply] at this
    exact this
  refine ⟨M.val 0 0, M.val 0 1, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, hd]
  · have e := congr_fun (congr_fun h1 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at e
    have : ((‖M.val 0 0‖^2 + ‖M.val 0 1‖^2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
      simp only [Fin.isValue, e]
    exact_mod_cast this

/-- 注意9の標準形の第2行。 -/
lemma SU2_form (M : SU 2) : M.val 1 0 = -star (M.val 0 1) ∧ M.val 1 1 = star (M.val 0 0) := by
  obtain ⟨a, b, hM, _⟩ := remark9 M
  simp [hM]

/-- `SU(2)` における負の単位行列。 -/
def minusI : SU 2 := ⟨-1, by
  constructor
  · simp [Matrix.mem_unitaryGroup_iff]
  · simp [Matrix.det_fin_two]⟩


/- {I, -I} : -I によって生成される最小の部分群 -/
def plusminusI : Subgroup (SU 2) := Subgroup.closure {minusI}

-- minusI ∈ SU 2 → -I * -I = I
lemma minusI_mul_minusI : minusI * minusI = 1 := by
  apply Subtype.ext
  show (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
  norm_num

-- minusI ∈ SU 2 → (-I)⁻¹ = -I
lemma minusI_inv : minusI⁻¹ = minusI := inv_eq_of_mul_eq_one_right minusI_mul_minusI

-- A ∈ Subgroup.closure {minusI} ↔ A = I ∨ A = -I
lemma mem_plusminusI (A : SU 2) : A ∈ plusminusI ↔ A = 1 ∨ A = minusI := by
  constructor
  · intro hA
    induction hA using Subgroup.closure_induction with
    | mem x hx => exact Or.inr hx
    | one => exact Or.inl rfl
    | mul x y _ _ ihx ihy =>
      rcases ihx with rfl | rfl <;> rcases ihy with rfl | rfl <;>
      simp [minusI_mul_minusI]
    | inv x _ ihx =>
      rcases ihx with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr minusI_inv
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.subset_closure rfl

/-- 行列をそのまま用いる SU(2) から SL(2, ℂ) への自然な準同型。 -/
def su2ToSL : SU 2 →* SL(2, ℂ) where
  toFun g := ⟨g.val, (mem_specialUnitaryGroup_iff.mp g.property).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

end
