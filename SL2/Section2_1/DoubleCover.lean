import SL2.Section2_1.Rotations
import SL2.Section2_1.Quaternions

/-! 原典の定理15（pp. 12–14）。命題13の群同型と四元数の共役作用を合成し、
`SU(2) → SO(3)` の全射性、核、商群の同型を示す。 -/

open Quaternion Matrix

noncomputable section

/-- SU(2) の行列の下段は上段の共役から定まる。 -/
lemma entries (hA : A ∈ SU 2) : A 1 1 = star (A 0 0) ∧ A 1 0 = -star (A 0 1) :=
  (SU2_form ⟨A, hA⟩).symm

/-- 行列の上段を命題13の四元数座標に移す。 -/
abbrev toQuat := SU2_to_U

/-- 四元数の座標から命題13の複素行列を作る。 -/
abbrev ofQuat := U_to_SU2

-- 四元数を行列に変換してから四元数に戻すと元の値になる。
@[simp] lemma toQuat_ofQuat (q : ℍ[ℝ]) : toQuat (ofQuat q) = q := rfl

-- toQuat が準同型, SU2_map_mul_U  と同じ
lemma toQuat_mul {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B ∈ SU 2) : toQuat (A * B) = toQuat A * toQuat B := by
  obtain ⟨hB11, hB10⟩ := entries hB
  apply Quaternion.ext <;>
  simp [SU2_to_U, Matrix.mul_apply, Fin.sum_univ_two, hB11, hB10, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im] <;> ring


-- SU(2) の行列に対応する四元数のノルムの二乗は 1 である。
lemma normSq_toQuat {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ SU 2) :
    Quaternion.normSq (toQuat A) = 1 :=
  unitQuaternion_normSq (SU2_equiv_U ⟨A, hA⟩)

-- ノルムが 1 の四元数に対応する行列は SU(2) に属する。
lemma ofQuat_mem {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) : ofQuat q ∈ SU 2 :=
  U_mem_SU2 ⟨q, mem_U_of_normSq hq⟩

/-- 命題13の群同型を準同型として用いる。 -/
def fSU : SU 2 →* U := SU2_equiv_U.toMonoidHom

-- すべての単位四元数が SU(2) の元の像として得られる。
lemma fSU_surjective : Function.Surjective fSU := SU2_equiv_U.surjective

-- 負の単位行列に対応する四元数は −1 である。
lemma fSU_minusI : fSU minusI = minusone := by
  apply Subtype.ext
  show SU2_to_U (-1 : Matrix (Fin 2) (Fin 2) ℂ) = -1
  apply Quaternion.ext <;> simp [SU2_to_U]

-- SU(2) の行列に対応する四元数が 1 なら行列は I₂ である。
lemma eq_one_of_toQuat_eq_one {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ SU 2) (h : toQuat A = 1) : A = 1 := by
  have hq : fSU ⟨A, hA⟩ = fSU 1 := (Subtype.ext h).trans (map_one fSU).symm
  exact congrArg Subtype.val (SU2_equiv_U.injective hq)

-- SU(2) の行列に対応する四元数が −1 なら行列は −I₂ である。
lemma eq_neg_one_of_toQuat_eq_neg_one {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ SU 2) (h : toQuat A = -1) : A = -1 := by
  have hq : fSU ⟨A, hA⟩ = fSU minusI := (Subtype.ext h).trans fSU_minusI.symm
  exact congrArg Subtype.val (SU2_equiv_U.injective hq)

/-- 定理15の被覆写像。単位四元数による純虚四元数の共役作用で与えられる。 -/
def su2ToSO3 : SU 2 →* SO 3 := hMat.comp fSU  -- hMat は U →* SO(3) の準同型, fSU は SU(2) →* U の準同型なので合成は準同型

-- 任意の3次元回転が SU(2) の元の像として得られる。
theorem su2ToSO3_surjective : Function.Surjective su2ToSO3 :=
  hMat_surjective.comp fSU_surjective

-- SU(2) から SO(3) への準同型の核が {I₂, −I₂} であることを示す。
theorem su2ToSO3_ker : su2ToSO3.ker = plusminusI := by
  ext A
  rw [su2ToSO3, MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    hMat_ker, mem_plusminusone, mem_plusminusI]
  constructor
  · rintro (h | h)
    · exact Or.inl (SU2_equiv_U.injective (h.trans (map_one fSU).symm))
    · exact Or.inr (SU2_equiv_U.injective (h.trans fSU_minusI.symm))
  · rintro (rfl | rfl)
    · exact Or.inl (map_one fSU)
    · exact Or.inr fSU_minusI

/-- 定理15。SU(2) から SO(3) への全射準同型で核が {±I₂} のものが存在する。 -/
theorem theorem_15 : ∃ π : SU 2 →* SO 3, Function.Surjective π ∧ π.ker = plusminusI :=
  ⟨su2ToSO3, su2ToSO3_surjective, su2ToSO3_ker⟩

-- 準同型定理, SU 2 ⧸ ker π ≃* Im π
-- 以下の仮定からなら, この同型が作れる
def theorem15 [plusminusI.Normal] (π : SU 2 →* SO 3) (surj : Function.Surjective π)
    (kern : π.ker = plusminusI) : SU 2 ⧸ plusminusI ≃* SO 3 :=
  (QuotientGroup.quotientMulEquivOfEq kern.symm).trans (QuotientGroup.quotientKerEquivOfSurjective π surj)

/-- `plusminusI = {I, -I}` は正規部分群 -/
instance plusminusI_normal : plusminusI.Normal := by
  rw [← su2ToSO3_ker]
  infer_instance

/-- 定理15による商群の同型。 -/
theorem SU2_quotient_mulEquiv_SO3 : Nonempty (SU 2 ⧸ plusminusI ≃* SO 3) :=
  ⟨theorem15 su2ToSO3 su2ToSO3_surjective su2ToSO3_ker⟩

end
