import SL3.Section3_5.CentralOrders

/-! §3.5.3 p.51. W と A₅ の生成元との関係。 -/
open Matrix
noncomputable section

-- 原始3乗根 ω を (−1+i√3)/2 で表す。
theorem sl3OmegaExplicit : sl3Omega = (-1 + (Real.sqrt 3 : ℂ)*Complex.I)/2 := by
  let a : ℝ := Real.pi - Real.pi/3
  have e : sl3Omega = Complex.exp (a * Complex.I) := by
    unfold sl3Omega sl3Root a; congr 1; push_cast; ring
  rw [e,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  unfold a
  rw [Real.sin_pi_sub,Real.cos_pi_sub,Real.cos_pi_div_three,Real.sin_pi_div_three]
  push_cast
  ring

-- i√15 を (2ω+1)√5 に書き換える。
theorem sl3Radical15 : Complex.I * (Real.sqrt 15 : ℂ) =
    (2 * sl3Omega + 1)*(Real.sqrt 5 : ℂ) := by
  have eq : Real.sqrt 15 = Real.sqrt 3 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]; norm_num
  rw [sl3OmegaExplicit,eq]
  push_cast
  ring

-- 複素数としての √5 の逆数は √5/5 に等しい。
theorem sl3Five_inv : (Real.sqrt 5 : ℂ)⁻¹ = (Real.sqrt 5 : ℂ)/5 := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination sl3Five_sq/5

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

-- W の二乗は単位行列である。
theorem sl3W2 : sl3W^2 = 1 := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,sl3W,sl3Z,sl3Lambda1,sl3Lambda2,sl3Radical15,sl3Five_inv,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1500000) [sl3Omega_sum,sl3Omega_cube,sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- W は符号付き交換行列 Q と可換である。
theorem sl3WQ : sl3W*sl3MinusSwap = sl3MinusSwap*sl3W := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,sl3W,sl3Z,sl3Lambda1,sl3Lambda2,sl3Radical15,sl3Five_inv,Matrix.mul_apply,Fin.sum_univ_succ]

-- W H₁ W を代表 W H₁⁴ の剰余類に書き直す。
theorem sl3Wswap1 : sl3W*sl3H1^1*sl3W = sl3H1^4*(sl3W*sl3H1^4) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,sl3W,sl3Z,sl3Lambda1,sl3Lambda2,sl3Radical15,sl3Five_inv,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1500000) [sl3Omega_sum,sl3Omega_cube,sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- W H₁² W を代表 W H₁² の剰余類に書き直す。
theorem sl3Wswap2 : sl3W*sl3H1^2*sl3W = sl3H1^2*sl3MinusSwap^1*(sl3W*sl3H1^2) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,sl3W,sl3Z,sl3Lambda1,sl3Lambda2,sl3Radical15,sl3Five_inv,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1500000) [sl3Omega_sum,sl3Omega_cube,sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- W H₁³ W を代表 W H₁³ の剰余類に書き直す。
theorem sl3Wswap3 : sl3W*sl3H1^3*sl3W = sl3H1^3*sl3MinusSwap^1*(sl3W*sl3H1^3) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,sl3W,sl3Z,sl3Lambda1,sl3Lambda2,sl3Radical15,sl3Five_inv,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1500000) [sl3Omega_sum,sl3Omega_cube,sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- W H₁⁴ W を代表 W H₁ の剰余類に書き直す。
theorem sl3Wswap4 : sl3W*sl3H1^4*sl3W = sl3H1^1*(sl3W*sl3H1^1) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,sl3W,sl3Z,sl3Lambda1,sl3Lambda2,sl3Radical15,sl3Five_inv,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1500000) [sl3Omega_sum,sl3Omega_cube,sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- W に右から H₃ を掛けると Q H₃ W になる。
theorem sl3WB0 : sl3W*sl3H1^0*sl3H3 = sl3MinusSwap*sl3H3*(sl3W*sl3H1^0) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,sl3W,sl3Z,sl3Lambda1,sl3Lambda2,sl3Radical15,sl3Five_inv,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1500000) [sl3Omega_sum,sl3Omega_cube,sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- W H₁ に右から H₃ を掛けると J の元と W H₁² の積になる。
theorem sl3WB1 : sl3W*sl3H1^1*sl3H3 = sl3Z*sl3H1^2*sl3H3*sl3H1^4*(sl3W*sl3H1^2) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,sl3W,sl3Z,sl3Lambda1,sl3Lambda2,sl3Radical15,sl3Five_inv,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1500000) [sl3Omega_sum,sl3Omega_cube,sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- W H₁² に右から H₃ を掛けると J の元と W H₁ の積になる。
theorem sl3WB2 : sl3W*sl3H1^2*sl3H3 = sl3Z^2*sl3H1^1*sl3H3*sl3H1^3*(sl3W*sl3H1^1) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,sl3W,sl3Z,sl3Lambda1,sl3Lambda2,sl3Radical15,sl3Five_inv,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1500000) [sl3Omega_sum,sl3Omega_cube,sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- W H₁³ に右から H₃ を掛けると J の元と W H₁⁴ の積になる。
theorem sl3WB3 : sl3W*sl3H1^3*sl3H3 = sl3Z^2*sl3H1^4*sl3H3*sl3H1^2*(sl3W*sl3H1^4) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,sl3W,sl3Z,sl3Lambda1,sl3Lambda2,sl3Radical15,sl3Five_inv,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1500000) [sl3Omega_sum,sl3Omega_cube,sl3Root5_pow,sl3Five_sq,sl3FifthSum]

-- W H₁⁴ に右から H₃ を掛けると J の元と W H₁³ の積になる。
theorem sl3WB4 : sl3W*sl3H1^4*sl3H3 = sl3Z*sl3H1^3*sl3H3*sl3H1^1*(sl3W*sl3H1^3) := by
  apply Subtype.ext
  simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3H1,sl3MinusSwap,sl3Q,sl3H3,sl3Golden,sl3S5,sl3T5,sl3W,sl3Z,sl3Lambda1,sl3Lambda2,sl3Radical15,sl3Five_inv,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind (ringSteps := 1500000) [sl3Omega_sum,sl3Omega_cube,sl3Root5_pow,sl3Five_sq,sl3FifthSum]


end
