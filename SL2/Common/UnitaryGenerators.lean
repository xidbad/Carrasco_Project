import SL2.Common.Generators
import SL2.Section2_1.Involutions

/-! # §§2.3–2.7　生成行列の SU(2) への持ち上げと回転群の位数 -/

open Matrix Complex Real MatrixGroups SpecialLinearGroup

noncomputable section

-- SU(2) から SL(2, ℂ) への自然な埋め込みは単射である。
theorem faithful : Function.Injective su2ToSL :=
  fun _ _ h => Subtype.ext (congrArg (fun a : SL(2, ℂ) => a.val) h)

-- 行列式が 1 の行列について、第2行が第1行から所定の共役関係で決まれば SU(2) に属する。
theorem unitary_of_entries (a : SL(2, ℂ))
    (hc : a.val 1 0 = -star (a.val 0 1)) (hd : a.val 1 1 = star (a.val 0 0)) :
    a.val ∈ SU 2 := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_,a.property⟩
  have he : star a.val = a.val.adjugate := by
    rw [Matrix.adjugate_fin_two]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [Matrix.star_apply,hc,hd]
  rw [he,Matrix.mul_adjugate,show a.val.det = 1 from a.property,one_smul]

-- 生成行列 j を SU(2) の元として定める。
def J : SU 2 := ⟨j.val, unitary_of_entries j (by simp [j]) (by simp [j])⟩

-- J の二乗は −I₂ である。
theorem J_sq : J * J = minusI := by
  apply Subtype.ext
  change j.val * j.val = -1
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [j, Matrix.mul_fin_two]

-- J に対応する四元数は虚数単位 j である。
theorem J_quat : (fSU J).val = (⟨0,0,1,0⟩ : Quaternion ℝ) := by
  change SU2_to_U j.val = _
  simp [SU2_to_U,j]

-- 生成行列 B を SU(2) の元として定める。
def Bu : SU 2 := ⟨B.val, unitary_of_entries B
  (by simp [B]; ring) (by simp [B,sub_eq_add_neg])⟩

-- B に対応する単位四元数の4成分はすべて 1/2 である。
theorem quaternion_B : (fSU Bu).val = (⟨1/2,1/2,1/2,1/2⟩ : Quaternion ℝ) := by
  change SU2_to_U B.val = _
  norm_num [SU2_to_U,B,Complex.mul_re,Complex.mul_im]

-- SU(2) の部分群とその SL(2, ℂ) での行列像は同じ位数を持つ。
theorem matrix_card {P : Subgroup (SU 2)} {L : Subgroup SL(2, ℂ)}
    (h : P.map su2ToSL = L) : Nat.card P = Nat.card L := by
  rw [← h,Subgroup.card_map_of_injective faithful]

-- J を含む位数 2m の部分群の回転像は位数 m である。
theorem rotation_card {P : Subgroup (SU 2)} {m : ℕ}
    (hj : J ∈ P) (hp : Nat.card P = 2*m) (hm : 0 < m) :
    Nat.card P.Gbar = m := by
  have : Finite P := Nat.finite_of_card_ne_zero (by omega)
  have he := (consequently P).1 (J_sq ▸ P.mul_mem hj hj)
  omega

-- J を含む部分群はその回転像の全逆像に等しい。
theorem full_preimage {P : Subgroup (SU 2)} (hj : J ∈ P) :
    P.Gbar.comap su2ToSO3 = P := by
  apply Subgroup.comap_map_eq_self
  rw [su2ToSO3_ker,plusminusI,Subgroup.closure_le,Set.singleton_subset_iff,← J_sq]
  exact P.mul_mem hj hj

end
