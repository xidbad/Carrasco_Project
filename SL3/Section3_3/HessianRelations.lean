import SL3.Common.Center
import SL3.Section3_3.Hessian

/-! §§3.3.1–3.3.3. 行列の等式を分母を払って検証する。 -/
open Matrix Subgroup
noncomputable section

-- 原始3乗根 ω を対角に並べたスカラー行列 Z を定める。
def sl3Z : SL3C := ⟨!![sl3Omega,0,0;0,sl3Omega,0;0,0,sl3Omega],by
  simp [det_fin_three]; linear_combination sl3Omega_cube⟩

-- Z が SL(3, ℂ) の中心に属することを示す。
theorem sl3Z_center : sl3Z ∈ sl3Center := by
  apply (sl3Example45 _).mpr
  refine ⟨1,by decide,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalar,diagonal,sl3Z]

-- Z は単位行列ではない。
theorem sl3Z_ne : sl3Z ≠ 1 := by
  intro e
  have h := congrArg (fun a : SL3C => a.val 0 0) e
  have ne : sl3Omega ≠ 1 := (Complex.isPrimitiveRoot_exp 3 (by decide)).ne_one (by decide)
  exact ne (by simpa [sl3Z] using h)

-- 共役で定めた P の全成分を ω と V の正規化係数で表す。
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
-- Z の三乗は単位行列である。
theorem sl3RelZ3 : sl3Z^3 = 1 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

-- S の三乗は単位行列である。
theorem sl3RelS3 : sl3S^3 = 1 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

-- T の三乗は単位行列である。
theorem sl3RelT3 : sl3T^3 = 1 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ]

-- 符号付き交換行列 Q の二乗は単位行列である。
theorem sl3RelQ2 : sl3MinusSwap^2 = 1 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ]

-- T と S を入れ替えると中心元 Z が現れる。
theorem sl3RelTS : sl3T*sl3S = sl3Z*sl3S*sl3T := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

-- Q による共役で S は S² に移る。
theorem sl3RelQS : sl3MinusSwap*sl3S = sl3S^2*sl3MinusSwap := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

-- Q による共役で T は T² に移る。
theorem sl3RelQT : sl3MinusSwap*sl3T = sl3T^2*sl3MinusSwap := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ]

-- V による共役で S は T に移る。
theorem sl3RelVS : sl3V*sl3S = sl3T*sl3V := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

-- V による共役で T は S² に移る。
theorem sl3RelVT : sl3V*sl3T = sl3S^2*sl3V := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

-- P による共役で S は S²T に移る。
theorem sl3RelPS : sl3P*sl3S = sl3S^2*sl3T*sl3P := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one,sl3P_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

-- P による共役で T は Z²ST に移る。
theorem sl3RelPT : sl3P*sl3T = sl3Z^2*sl3S*sl3T*sl3P := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one,sl3P_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

-- P の二乗を S²Q と表す。
theorem sl3RelP2 : sl3P^2 = sl3S^2*sl3MinusSwap := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one,sl3P_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

-- 積 PV を Z²TQVP に書き換える。
theorem sl3RelPV : sl3P*sl3V = sl3Z^2*sl3T*sl3MinusSwap*sl3V*sl3P := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one,sl3P_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

-- 対角行列 U と S は可換である。
theorem sl3RelUS : sl3U*sl3S = sl3S*sl3U := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

-- U による共役で T は S²T に移る。
theorem sl3RelUT : sl3U*sl3T = sl3S^2*sl3T*sl3U := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

-- U による共役で P は Z²SQVP に移る。
theorem sl3RelUP : sl3U*sl3P = sl3Z^2*sl3S*sl3MinusSwap*sl3V*sl3P*sl3U := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one,sl3P_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [show sl3Den = sl3Omega - sl3Omega^2 from rfl, sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

-- U の三乗は中心元 Z² に等しい。
theorem sl3RelU3 : sl3U^3 = sl3Z^2 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Z,sl3S,sl3T,sl3MinusSwap,sl3Q,sl3U,sl3V,sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube,sl3Omega_sum,sl3Epsilon_cube,sl3Den_sq,sl3Den_ne]

end
