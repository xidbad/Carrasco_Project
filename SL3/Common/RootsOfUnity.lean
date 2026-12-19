import Mathlib.RingTheory.RootsOfUnity.Complex
import SL3.Basic

/-! §§3.1、3.3–3.5　生成行列で使う 1 の冪根。 -/
open Matrix
noncomputable section

def sl3Root (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / n)
def sl3Omega := sl3Root 3

theorem sl3Omega_cube : sl3Omega ^ 3 = 1 :=
  (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_eq_one

theorem sl3Root5_pow : sl3Root 5 ^ 5 = 1 := (Complex.isPrimitiveRoot_exp 5 (by decide)).pow_eq_one

theorem sl3Five_sq : (Real.sqrt 5 : ℂ)^2 = 5 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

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
