import SL2.Common
import Mathlib.Tactic.LinearCombination

/-! 原典の命題16（pp. 14–15）。SU(2) の位数2の元は −I₂ に一致する。 -/

open Matrix

noncomputable section

/-- 行列式1の2次複素行列が単位行列と異なり、2乗して単位行列になれば −I₂ に等しい。 -/
theorem eq_neg_one_of_det_one_of_sq_eq_one (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : M.det = 1) (hsq : M * M = 1) (hne : M ≠ 1) : M = -1 := by
  set a := M 0 0 with ha_def
  set b := M 0 1 with hb_def
  set c := M 1 0 with hc_def
  set d := M 1 1 with hd_def
  have hd : a * d - b * c = 1 := by rw [Matrix.det_fin_two] at hdet; exact hdet
  have e00 : a * a + b * c = 1 := by  -- M * M = 1 の (0, 0) 成分
    have := congrFun (congrFun hsq 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using this
  have e01 : a * b + b * d = 0 := by  -- M * M = 1 の (0, 1) 成分
    have := congrFun (congrFun hsq 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using this
  have e10 : c * a + d * c = 0 := by  -- M * M = 1 の (1, 0) 成分
    have := congrFun (congrFun hsq 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using this
  -- a + d = 0 だと det = -1 → ∵ d = -a, det = a * d - b * c = -a^2 - b * c = - (a^2 + b * c) = -1
  have hsum : a + d ≠ 0 := by
    intro h
    have h2 : (0 : ℂ) = 2 := by linear_combination hd + e00 - a * h
    norm_num at h2
  have hb : b = 0 := by
    rcases mul_eq_zero.1 (show b * (a + d) = 0 by linear_combination e01) with h | h
    · exact h
    · exact absurd h hsum
  have hc : c = 0 := by
    rcases mul_eq_zero.1 (show c * (a + d) = 0 by linear_combination e10) with h | h
    · exact h
    · exact absurd h hsum
  have haa : a * a = 1 := by rw [hb, hc] at e00; linear_combination e00
  have had : a * d = 1 := by rw [hb, hc] at hd; linear_combination hd
  have hda : d = a := by
    rcases mul_eq_zero.1 (show a * (d - a) = 0 by linear_combination had - haa) with h | h
    · exact absurd haa (by rw [h]; norm_num)
    · linear_combination h
  rcases mul_eq_zero.1 (show (a - 1) * (a + 1) = 0 by linear_combination haa) with h | h
  · -- `a = 1` だと M = 1 となるので矛盾
    refine absurd ?_ hne
    have ha : a = 1 := by linear_combination h
    rw [Matrix.eta_fin_two M, ← ha_def, ← hb_def, ← hc_def, ← hd_def, ha, hb, hc, hda, ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have ha : a = -1 := by linear_combination h
    rw [Matrix.eta_fin_two M, ← ha_def, ← hb_def, ← hc_def, ← hd_def, ha, hb, hc, hda, ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- U ∈ SU(2), order U = 2 ならば U = -I₂ -/
theorem prop16 (U : SU 2) (hU : orderOf U = 2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  have hsq : U ^ 2 = 1 := by
    have h := pow_orderOf_eq_one U
    rwa [hU] at h
  have hne : U ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hU
    exact absurd hU (by norm_num)
  have hdet : (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
  have hsq' : (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    have : ((U ^ 2 : SU 2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [hsq]; rfl
    simpa [pow_two] using this
  have hne' : (U : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1 := by
    intro h
    exact hne (Subtype.ext h)
  exact eq_neg_one_of_det_one_of_sq_eq_one _ hdet hsq' hne'

end
