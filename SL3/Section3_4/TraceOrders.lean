import SL3.Section3_4.Multipliers
import Mathlib.LinearAlgebra.Matrix.Trace

/-! §3.4.1　逆元と共役な行列のトレース。 -/
open Matrix Subgroup
noncomputable section

abbrev sl3Tr (g : SL3C) : ℂ := g.val.trace

theorem sl3TrConj (P g : SL3C) : sl3Tr (P*g*P⁻¹) = sl3Tr g := by
  unfold sl3Tr
  rw [SpecialLinearGroup.coe_mul,trace_mul_comm,← SpecialLinearGroup.coe_mul,
    inv_mul_cancel_left]

theorem sl3TrSquare (g : SL3C) : sl3Tr (g^2) = sl3Tr g ^ 2 - 2 * sl3Tr g⁻¹ := by
  rw [sq]
  change (g.val * g.val).trace = g.val.trace ^ 2 - 2 * g.val.adjugate.trace
  simp [adjugate_fin_three,trace,Fin.sum_univ_succ,Matrix.mul_apply]
  ring

theorem sl3TrCube (g : SL3C) : sl3Tr (g^3) = sl3Tr g ^ 3 - 3 * sl3Tr g * sl3Tr g⁻¹ + 3 := by
  have d := g.property
  rw [det_fin_three] at d
  rw [pow_succ,sq]
  change (g.val * g.val * g.val).trace = g.val.trace ^ 3 - 3 * g.val.trace * g.val.adjugate.trace + 3
  simp [adjugate_fin_three,trace,Fin.sum_univ_succ,Matrix.mul_apply]
  linear_combination 3*d

theorem sl3TrNeThree {g : SL3C} {n : ℕ} (o : orderOf g = n) (hn : 1 < n)
    (inv : sl3Tr g⁻¹ = sl3Tr g) : sl3Tr g ≠ 3 := by
  have : Finite (zpowers g) := sl3FiniteCard ((Nat.card_zpowers g).trans o) (by omega)
  obtain ⟨P,h⟩ := sl3SimultaneousDiagonal (G:=zpowers g) (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ((Commute.refl g).zpow_left i |>.zpow_right j).eq)
  obtain ⟨a,e⟩ := h g (mem_zpowers _)
  intro tr
  let x := P*g*P⁻¹
  have t : x.val.trace = 3 := (sl3TrConj P g).trans tr
  have u : x.val.adjugate.trace = 3 := by
    change sl3Tr (P*g*P⁻¹)⁻¹ = 3
    rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← mul_assoc,sl3TrConj,inv,tr]
  have d := x.property
  change x.val = _ at e
  rw [e,det_diagonal] at d
  rw [e] at t u
  rw [adjugate_fin_three] at u
  simp [trace,Fin.sum_univ_succ,Fin.prod_univ_succ] at t u d
  have all (i : Fin 3) : a i = 1 := by
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
    fin_cases i
    · change (a 0 - 1)^3 = 0
      linear_combination (a 0)^2 * t - (a 0) * u + d
    · change (a 1 - 1)^3 = 0
      linear_combination (a 1)^2 * t - (a 1) * u + d
    · change (a 2 - 1)^3 = 0
      linear_combination (a 2)^2 * t - (a 2) * u + d
  have eq : x = 1 := by
    apply Subtype.ext
    rw [e,show a = fun _ => 1 from funext all]
    simp
  have z : g = 1 := (MulAut.conj P).injective (eq.trans (map_one _).symm)
  rw [z,orderOf_one] at o; omega

theorem sl3TrTwo {g : SL3C} (o : orderOf g = 2) : sl3Tr g = -1 := by
  have e : g^2 = 1 := o ▸ pow_orderOf_eq_one g
  have i : g⁻¹ = g := inv_eq_of_mul_eq_one_right (by rw [← sq,e])
  have t := sl3TrSquare g
  rw [i,e,show sl3Tr 1 = 3 by simp [sl3Tr]] at t
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (sl3Tr g - 3) * (sl3Tr g - -1) = 0 by linear_combination -t)).resolve_left
  exact sub_ne_zero.mpr (sl3TrNeThree o (by decide) (by rw [i]))

theorem sl3TrThree {g : SL3C} (o : orderOf g = 3)
    (inv : sl3Tr g⁻¹ = sl3Tr g) : sl3Tr g = 0 := by
  have i : g^2 = g⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact orderOf_dvd_iff_pow_eq_one.mp (by rw [o]))
  have h := sl3TrSquare g
  rw [i,inv] at h
  exact (mul_eq_zero.mp (show (sl3Tr g - 3) * sl3Tr g = 0 by linear_combination -h)).resolve_left
    (sub_ne_zero.mpr (sl3TrNeThree o (by decide) inv))

theorem sl3TrFive {g : SL3C} (o : orderOf g = 5)
    (inv : sl3Tr g⁻¹ = sl3Tr g) : sl3Tr g ^ 2 - sl3Tr g - 1 = 0 := by
  have i : g^3 = (g⁻¹)^2 := by
    rw [_root_.inv_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,show 3+2=5 by decide,← o,pow_orderOf_eq_one]
  have h := sl3TrCube g
  rw [i,sl3TrSquare,inv_inv,inv] at h
  exact (mul_eq_zero.mp (show (sl3Tr g - 3) * (sl3Tr g ^ 2 - sl3Tr g - 1) = 0 by
    linear_combination -h)).resolve_left (sub_ne_zero.mpr (sl3TrNeThree o (by decide) inv))

end
