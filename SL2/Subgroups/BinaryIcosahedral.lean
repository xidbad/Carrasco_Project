import SL2.Subgroups.Generators

/-! Carrasco §2.7. 二項二十面体群の生成行列と部分群。 -/

open MatrixGroups Matrix Complex SpecialLinearGroup

noncomputable section

def D : SL(2, ℂ) :=
  let M : Matrix (Fin 2) (Fin 2) ℂ :=  !![(ε 5)^3, 0; 0, (ε 5)^2]
  ⟨M, by
    simp [M, ε]; ring_nf
    rw [← exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_comm, mul_assoc]
    simp
    rw [mul_comm, ← mul_assoc, exp_two_pi_mul_I]⟩

def E : SL(2, ℂ) :=
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 : ℂ) / (Real.sqrt 5)) • !![-(ε 5) + (ε 5)^4, (ε 5)^2 - (ε 5)^3; (ε 5)^2 - (ε 5)^3, (ε 5) - (ε 5)^4]
  ⟨M, by
    have hε : (ε 5)^5 = 1 := by
      simp [ε, ← Complex.exp_nat_mul]
      rw [mul_comm]
      simp
    have h : (√5 : ℂ) ^ 2 = 5 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      rw [ofReal_ofNat]
    simp [M]
    ring_nf; field_simp; rw [h]
    rw [show ε 5 ^ 6 = ε 5 by
      calc
        ε 5 ^ 6 = ε 5 ^ 5 * ε 5 := by ring
        _ = 1 * ε 5 := by rw [hε]
        _ = ε 5 := by ring]
    have eps5_cyclotomic :
        1 + ε 5 + (ε 5)^2 + (ε 5)^3 + (ε 5)^4 = 0 := by
      have hpow : (ε 5)^5 = 1 := hε
      have hne : ε 5 ≠ 1 := by
        rw [ε, ne_eq]
        intro neq
        have heq : 5 ∣ 1 := by
          rw [← Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by norm_num)]
          rw [← neq, Nat.cast_one, mul_one, Nat.cast_ofNat]
        norm_num at heq
      have hfactor :
       ((ε 5) - 1) * (1 + ε 5 + (ε 5)^2 + (ε 5)^3 + (ε 5)^4) = 0 :=
      calc
        _ = (ε 5)^5 - 1 := by ring
        _ = 0 := by rw [hpow]; ring
      rcases mul_eq_zero.mp hfactor with h | h
      · exact False.elim (hne (sub_eq_zero.mp h))
      · exact h
    calc
      _ = ε 5 ^ 2 * (5 * ε 5 ^ 3 -(1 + ε 5 + (ε 5)^2 + (ε 5)^3 + (ε 5)^4)) := by ring
      _ = ε 5 ^ 2 * (5 * ε 5 ^ 3 - 0) := by rw [eps5_cyclotomic]
      _ = ε 5 ^ 2 * (5 * ε 5 ^ 3) := by rw [sub_zero]
      _ = 5 * (ε 5 ^ 2 * ε 5 ^ 3) := by ring
      _ = 5 * ε 5 ^ 5 := by ring
      _ = 5 := by rw [hε, mul_one]⟩

/-- 二項二十面体群を生成行列から定める。 -/
def BI120_subgroup : Subgroup SL(2, ℂ) := Subgroup.closure {j, D, E}

def BI120 : Set SL(2, ℂ) := BI120_subgroup

end
