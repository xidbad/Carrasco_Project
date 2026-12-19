import SL3.Common.Center
import SL3.«Section3.3».Hessian

/-! §§3.3.1–3.3.3. 行列の等式を分母を払って検証する。 -/
open Matrix Subgroup
noncomputable section

def sl3Z : SL3C := ⟨!![sl3Omega,0,0;0,sl3Omega,0;0,0,sl3Omega],by
  simp [det_fin_three]; linear_combination sl3Omega_cube⟩

theorem sl3Z_center : sl3Z ∈ sl3Center := by
  apply (sl3Example45 _).mpr
  refine ⟨1,by decide,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalar,diagonal,sl3Z]

theorem sl3Z_ne : sl3Z ≠ 1 := by
  intro e
  have h := congrArg (fun a : SL3C => a.val 0 0) e
  have ne : sl3Omega ≠ 1 := (Complex.isPrimitiveRoot_exp 3 (by decide)).ne_one (by decide)
  exact ne (by simpa [sl3Z] using h)

theorem sl3P_matrix : sl3P.val = sl3Den⁻¹ •
    !![1,1,sl3Omega^2;1,sl3Omega,sl3Omega;sl3Omega,1,sl3Omega] := by
  apply (show Function.Injective (fun M : Mat3C => M * sl3U.val) from by
    intro a b h
    have e := congrArg (fun M : Mat3C => M * (sl3U⁻¹).val) h
    have u : sl3U.val * (sl3U⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel sl3U)
    simpa only [Matrix.mul_assoc,u,Matrix.mul_one] using e)
  dsimp only
  rw [show sl3P.val * sl3U.val = sl3U.val * sl3V.val from
    congrArg Subtype.val (show sl3P * sl3U = sl3U * sl3V by simp [sl3P])]
  rw [smul_mul_assoc]
  change sl3U.val * (sl3Den⁻¹ • sl3Fourier) = _
  rw [mul_smul_comm]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Fourier,sl3U] <;>
    first | ring1 | linear_combination sl3Epsilon * sl3Omega_cube |
      linear_combination -sl3Epsilon * sl3Omega_cube

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
theorem sl3RelZ3 : sl3Z^3 = 1 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

theorem sl3RelS3 : sl3S^3 = 1 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

theorem sl3RelT3 : sl3T^3 = 1 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ]

theorem sl3RelQ2 : sl3MinusSwap^2 = 1 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ]

theorem sl3RelTS : sl3T*sl3S = sl3Z*sl3S*sl3T := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

theorem sl3RelQS : sl3MinusSwap*sl3S = sl3S^2*sl3MinusSwap := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

theorem sl3RelQT : sl3MinusSwap*sl3T = sl3T^2*sl3MinusSwap := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ]

theorem sl3RelVS : sl3V*sl3S = sl3T*sl3V := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

theorem sl3RelVT : sl3V*sl3T = sl3S^2*sl3V := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

theorem sl3RelPS : sl3P*sl3S = sl3S^2*sl3T*sl3P := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one,sl3P_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

theorem sl3RelPT : sl3P*sl3T = sl3Z^2*sl3S*sl3T*sl3P := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one,sl3P_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

theorem sl3RelP2 : sl3P^2 = sl3S^2*sl3MinusSwap := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one,sl3P_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

theorem sl3RelPV : sl3P*sl3V = sl3Z^2*sl3T*sl3MinusSwap*sl3V*sl3P := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one,sl3P_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

theorem sl3RelUS : sl3U*sl3S = sl3S*sl3U := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

theorem sl3RelUT : sl3U*sl3T = sl3S^2*sl3T*sl3U := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

theorem sl3RelUP : sl3U*sl3P = sl3Z^2*sl3S*sl3MinusSwap*sl3V*sl3P*sl3U := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one,sl3P_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [show sl3Den = sl3Omega - sl3Omega^2 from rfl, sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

theorem sl3RelU3 : sl3U^3 = sl3Z^2 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

end
