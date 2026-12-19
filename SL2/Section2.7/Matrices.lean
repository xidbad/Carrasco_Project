import SL2.«Section2.4».Matrices

/-! # §2.7　二項二十面体群の生成行列と二項二面体部分群 -/

open MatrixGroups Matrix Complex SpecialLinearGroup Equiv Quaternion

noncomputable section

-- 1 の原始 5 乗根の 3 乗と 2 乗を対角成分とする生成行列 D を定める。
def D : SL(2, ℂ) :=
  let M : Matrix (Fin 2) (Fin 2) ℂ :=  !![(ε 5)^3, 0; 0, (ε 5)^2]
  ⟨M, by
    simp [M, ε]; ring_nf
    rw [← exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_comm, mul_assoc]
    simp
    rw [mul_comm, ← mul_assoc, exp_two_pi_mul_I]⟩

-- 1 の原始 5 乗根のべきの差を用いて生成行列 E を定め、行列式が 1 であることを示す。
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

-- 二項二十面体群 BI120_subgroup の元全体を集合として表す。
def BI120 : Set SL(2, ℂ) := BI120_subgroup

-- 剰余類の分解に用いる二項二面体群 BD20 を H と略記する。
abbrev H := BD4n_subgroup 5

-- D が二項二面体群の対角生成元 A 5 の符号を反転した行列であることを示す。
lemma D_eq : D = -A 5 := by
  have hz : ε 5 ^ 3 = -ε 10 := by
    unfold ε
    rw [← Complex.exp_nat_mul, ← neg_one_mul, ← exp_pi_mul_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hp : ε 5 ^ 5 = 1 := (Complex.isPrimitiveRoot_exp 5 (by decide)).pow_eq_one
  have hi : ε 5 ^ 2 = -(ε 10)⁻¹ := by
    rw [← inv_neg, ← hz]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add]
    exact hp
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_neg]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [D, A, M, hz, hi]

-- D の 5 乗が単位行列になることを示す。
lemma D_five : D ^ 5 = 1 := by
  rw [D_eq, Odd.neg_pow (by decide : Odd 5), ← h₂ 5 (by decide), j_sq, neg_neg]

-- j と E の積の順序を入れ替えると符号が反転することを示す。
lemma jE : j * E = -(E * j) := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_mul]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [E, j] <;> ring

-- E の逆行列が −E であることから、E の 2 乗が負の単位行列になることを示す。
lemma E_sq : E * E = -1 := by
  have h : E⁻¹ = -E := by
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_neg, Matrix.adjugate_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [E] <;> ring
  have he := mul_inv_cancel E
  rw [h, mul_neg, neg_eq_iff_eq_neg] at he
  exact he

-- H の元は対角または反対角だが、E の第 1 行の両成分は非零である。
lemma E_outside : E ∉ H := by
  have hroot := Complex.isPrimitiveRoot_exp 5 (by decide)
  change IsPrimitiveRoot (ε 5) 5 at hroot
  have hn : ε 5 ≠ 0 := hroot.ne_zero (by decide)
  have hne : ε 5 ^ 4 ≠ ε 5 := by
    intro h
    have h3 : ε 5 ^ 3 = 1 := mul_right_cancel₀ hn (by rw [← pow_succ, h, one_mul])
    exact (by decide : ¬ 5 ∣ 3) ((hroot.pow_eq_one_iff_dvd 3).mp h3)
  have hne' : ε 5 ^ 2 ≠ ε 5 ^ 3 := by
    intro h
    rw [pow_succ (ε 5) 2] at h
    exact hroot.ne_one (by decide) (mul_left_cancel₀ (pow_ne_zero 2 hn) (by rw [← h, mul_one]))
  intro h
  change E ∈ BD4n 5 at h
  rw [binary_dihedral_mem 5 (by decide)] at h
  obtain ⟨k, hk | hk⟩ := h
  all_goals
    obtain ⟨n, hn'⟩ := (show IsOfFinOrder (A 5) from orderOf_pos_iff.mp
      (by rw [show orderOf (A 5) = 10 from orderOf_M 10 (by decide)]; decide)).mem_powers_iff_mem_zpowers.mpr
      (Subgroup.zpow_mem_zpowers (A 5) k)
    rw [← hn'] at hk
  · have he := congrArg (fun g : SL(2, ℂ) => g.val 0 1) hk
    simp only [SpecialLinearGroup.coe_pow] at he
    simp [E, A, M, diagonal_pow, sub_ne_zero.mpr hne'] at he
  · have he := congrArg (fun g : SL(2, ℂ) => g.val 0 0) hk
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_pow] at he
    simp [E, A, M, j, diagonal_pow, neg_add_eq_sub, sub_ne_zero.mpr hne] at he

end
