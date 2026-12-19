import Mathlib.RingTheory.RootsOfUnity.Complex
import SL3.Common.Basic

/-! §§3.1、3.3–3.5　生成行列で使う 1 の冪根。 -/
open Matrix
noncomputable section

-- 複素指数関数で 1 の標準的な n 乗根を定める。
def sl3Root (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / n)
-- 標準の原始3乗根を ω とおく。
def sl3Omega := sl3Root 3

-- ω の三乗は 1 である。
theorem sl3Omega_cube : sl3Omega ^ 3 = 1 :=
  (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_eq_one

-- 原始5乗根の5乗は 1 である。
theorem sl3Root5_pow : sl3Root 5 ^ 5 = 1 := (Complex.isPrimitiveRoot_exp 5 (by decide)).pow_eq_one

-- 複素数に埋め込んだ √5 の二乗は 5 である。
theorem sl3Five_sq : (Real.sqrt 5 : ℂ)^2 = 5 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

-- 原始5乗根とその4乗の和を (√5 − 1)/2 で表す。
theorem sl3FifthSum : sl3Root 5 + sl3Root 5 ^ 4 = (-1 + (Real.sqrt 5 : ℂ))/2 := by
  have inv : sl3Root 5 ^ 4 = (sl3Root 5)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact sl3Root5_pow)
  let a : ℝ := 2 * (Real.pi / 5)
  have e : sl3Root 5 = Complex.exp (a * Complex.I) := by
    unfold sl3Root a; congr 1; push_cast; ring
  rw [inv,e,← Complex.exp_neg,← neg_mul,Complex.exp_mul_I,Complex.exp_mul_I,
    Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos]
  unfold a
  rw [Real.cos_two_mul,Real.cos_pi_div_five]
  push_cast
  linear_combination sl3Five_sq / 4

end
