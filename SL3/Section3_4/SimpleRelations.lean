import SL3.Section3_4.Simple

/-! §§3.4.1–3.4.2. (H) と (I) の生成元の関係式。 -/
open Matrix
noncomputable section

-- 原始7乗根の7乗は 1 である。
theorem sl3Root7_pow : sl3Root 7 ^ 7 = 1 := (Complex.isPrimitiveRoot_exp 7 (by decide)).pow_eq_one
-- 原始7乗根の 0 乗から 6 乗までの和は零である。
theorem sl3SeventhSum : sl3Root 7 ^ 6 + sl3Root 7 ^ 5 + sl3Root 7 ^ 4 +
    sl3Root 7 ^ 3 + sl3Root 7 ^ 2 + sl3Root 7 + 1 = 0 := by
  have hz : IsPrimitiveRoot (sl3Root 7) 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  apply (mul_eq_zero.mp (show (_ : ℂ) * (sl3Root 7 - 1) = 0 by
    linear_combination sl3Root7_pow)).resolve_right (sub_ne_zero.mpr (hz.ne_one (by decide)))

set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

-- 生成元 I₂ の正規化係数を (A+B+C)/7 で表す。
theorem sl3Den7_inv : sl3Den7⁻¹ = (sl3A7+sl3B7+sl3C7)/7 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← neg_neg (sl3A7+sl3B7+sl3C7)]
  change sl3Den7 * (-sl3Den7/7) = 1
  linear_combination -sl3Den7_sq / 7

-- H₁ の5乗は単位行列である。
theorem sl3H5 : sl3H1^5 = 1 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- Q による共役で H₁ は逆元 H₁⁴ に移る。
theorem sl3Hflip : sl3MinusSwap*sl3H1 = sl3H1^4*sl3MinusSwap := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- H₃ の二乗は単位行列である。
theorem sl3B2 : sl3H3^2 = 1 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- H₃ と Q は可換である。
theorem sl3BQ : sl3H3*sl3MinusSwap = sl3MinusSwap*sl3H3 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,Matrix.mul_apply,Fin.sum_univ_succ]

-- I₁ の7乗は単位行列である。
theorem sl3I7 : sl3I1^7 = 1 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3I1,sl3T,sl3I2,sl3Den7_inv,sl3A7,sl3B7,sl3C7,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root7_pow,sl3SeventhSum]

-- T による共役で I₁ は I₁² に移る。
theorem sl3Iflip : sl3T*sl3I1 = sl3I1^2*sl3T := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3I1,sl3T,sl3I2,sl3Den7_inv,sl3A7,sl3B7,sl3C7,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root7_pow,sl3SeventhSum]

-- I₂ の二乗は単位行列である。
theorem sl3C2 : sl3I2^2 = 1 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3I1,sl3T,sl3I2,sl3Den7_inv,sl3A7,sl3B7,sl3C7,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root7_pow,sl3SeventhSum]

-- I₂ による共役で T は T² に移る。
theorem sl3CT : sl3I2*sl3T = sl3T^2*sl3I2 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3I1,sl3T,sl3I2,sl3Den7_inv,sl3A7,sl3B7,sl3C7,Matrix.mul_apply,Fin.sum_univ_succ]

-- H₃ H₁ H₃ を代表 H₃ H₁⁴ の剰余類に書き直す。
theorem sl3Hswap1 : sl3H3*sl3H1^1*sl3H3 = sl3H1^4*(sl3H3*sl3H1^4) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- H₃ H₁² H₃ を代表 H₃ H₁² の剰余類に書き直す。
theorem sl3Hswap2 : sl3H3*sl3H1^2*sl3H3 = sl3H1^2*sl3MinusSwap^1*(sl3H3*sl3H1^2) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- H₃ H₁³ H₃ を代表 H₃ H₁³ の剰余類に書き直す。
theorem sl3Hswap3 : sl3H3*sl3H1^3*sl3H3 = sl3H1^3*sl3MinusSwap^1*(sl3H3*sl3H1^3) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- H₃ H₁⁴ H₃ を代表 H₃ H₁ の剰余類に書き直す。
theorem sl3Hswap4 : sl3H3*sl3H1^4*sl3H3 = sl3H1^1*(sl3H3*sl3H1^1) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- I₂ I₁ I₂ を代表 I₂ I₁³ の剰余類に書き直す。
theorem sl3Iswap1 : sl3I2*sl3I1^1*sl3I2 = sl3I1^3*sl3T^2*(sl3I2*sl3I1^3) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3I1,sl3T,sl3I2,sl3Den7_inv,sl3A7,sl3B7,sl3C7,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root7_pow,sl3SeventhSum]

-- I₂ I₁² I₂ を代表 I₂ I₁⁵ の剰余類に書き直す。
theorem sl3Iswap2 : sl3I2*sl3I1^2*sl3I2 = sl3I1^5*(sl3I2*sl3I1^5) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3I1,sl3T,sl3I2,sl3Den7_inv,sl3A7,sl3B7,sl3C7,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root7_pow,sl3SeventhSum]

-- I₂ I₁³ I₂ を代表 I₂ I₁ の剰余類に書き直す。
theorem sl3Iswap3 : sl3I2*sl3I1^3*sl3I2 = sl3I1^1*sl3T^1*(sl3I2*sl3I1^1) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3I1,sl3T,sl3I2,sl3Den7_inv,sl3A7,sl3B7,sl3C7,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root7_pow,sl3SeventhSum]

-- I₂ I₁⁴ I₂ を代表 I₂ I₁⁶ の剰余類に書き直す。
theorem sl3Iswap4 : sl3I2*sl3I1^4*sl3I2 = sl3I1^6*sl3T^1*(sl3I2*sl3I1^6) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3I1,sl3T,sl3I2,sl3Den7_inv,sl3A7,sl3B7,sl3C7,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root7_pow,sl3SeventhSum]

-- I₂ I₁⁵ I₂ を代表 I₂ I₁² の剰余類に書き直す。
theorem sl3Iswap5 : sl3I2*sl3I1^5*sl3I2 = sl3I1^2*(sl3I2*sl3I1^2) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3I1,sl3T,sl3I2,sl3Den7_inv,sl3A7,sl3B7,sl3C7,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root7_pow,sl3SeventhSum]

-- I₂ I₁⁶ I₂ を代表 I₂ I₁⁴ の剰余類に書き直す。
theorem sl3Iswap6 : sl3I2*sl3I1^6*sl3I2 = sl3I1^4*sl3T^2*(sl3I2*sl3I1^4) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3I1,sl3T,sl3I2,sl3Den7_inv,sl3A7,sl3B7,sl3C7,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1000000) [sl3Root7_pow,sl3SeventhSum]


end
