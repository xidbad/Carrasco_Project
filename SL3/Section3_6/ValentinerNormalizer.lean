import SL3.Section3_5.ProjectiveModels
import SL3.Section3_6.ValentinerCosets

/-! §3.6 p.52. (L) の正規化群の計算。Q と可換な元のうち (0,0) 成分が
1/√5 になるのは H₃ と W だけである。 -/
open Matrix Subgroup
noncomputable section

-- L の元で Q と可換かつ左上成分が 1/√5 なら H₃ または W である。
theorem sl3Lrow {v : SL3C} (m : v ∈ sl3L) (e : v*sl3MinusSwap = sl3MinusSwap*v)
    (entry : v.val 0 0 = (Real.sqrt 5 : ℂ)⁻¹) : v = sl3H3 ∨ v = sl3W := by
  obtain ⟨z,hz,q,hq,r⟩ := sl3LFixQ m e
  obtain ⟨l,_,eq⟩ := (sl3Example45 _).mp hz
  let a := sl3Omega^l
  have cube : a^3 = 1 := by
    unfold a; rw [← pow_mul,mul_comm l,pow_mul,sl3Omega_cube,one_pow]
  have row (g : SL3C) : (z*g).val 0 0 = a*g.val 0 0 := by
    rw [SpecialLinearGroup.coe_mul,← eq]
    simp [a,scalar,diagonal_mul]
  have hq' : q ∈ sl3HPair := by
    rcases hq with rfl|rfl
    · exact one_mem _
    · exact subset_closure (by simp)
  have f (g : SL3C) (u : v = z*(q*g)) :
      ((Real.sqrt 5 : ℂ)⁻¹)^6 = (g.val 0 0)^6 := by
    obtain ⟨b,hb,w⟩ := sl3Hrow _ hq' g
    have c : a^6 = 1 := by rw [show 6 = 3*2 by decide,pow_mul,cube,one_pow]
    have b6 : b^6 = 1 := by rcases hb with rfl|rfl <;> norm_num
    rw [← entry,u,row,w,mul_pow,mul_pow,c,b6,one_mul,one_mul]
  have g5 : ((Real.sqrt 5 : ℂ)⁻¹)^2 = 1/5 := by rw [inv_pow,sl3Five_sq,one_div]
  have exactg (g : SL3C) (u : v = z*(q*g)) (eg : g.val 0 0 = (Real.sqrt 5 : ℂ)⁻¹) :
      v = g := by
    have nz : (Real.sqrt 5 : ℂ)⁻¹ ≠ 0 := by norm_num
    rw [u,row] at entry
    have ao : a = 1 := by
      rcases hq with rfl|rfl
      · rw [one_mul,eg] at entry
        exact mul_right_cancel₀ nz (entry.trans (one_mul _).symm)
      · rw [SpecialLinearGroup.coe_mul,Matrix.mul_apply] at entry
        simp [sl3MinusSwap,sl3Q,Fin.sum_univ_succ,eg] at entry
        have neg : a = -1 := mul_right_cancel₀ nz (by linear_combination -entry)
        rw [neg] at cube
        norm_num at cube
    have zo : z = 1 := by
      apply Subtype.ext
      change z.val = (1 : Mat3C)
      rw [← eq,show sl3Omega^l = 1 from ao,map_one]
    rw [u,zo,one_mul]
    rcases hq with rfl|rfl
    · rw [one_mul]
    · rw [ao,one_mul,SpecialLinearGroup.coe_mul,Matrix.mul_apply] at entry
      simp [sl3MinusSwap,sl3Q,Fin.sum_univ_succ,eg] at entry
      exact (nz (by linear_combination -entry/2)).elim
  rcases r with r|r|r|r
  · have h := f 1 (by rw [mul_one,r])
    rw [show 6 = 2*3 by decide,pow_mul,g5] at h
    norm_num at h
  · exact .inl (exactg _ r (by simp [sl3H3,sl3Golden]))
  · exact .inr (exactg _ r (by simp [sl3W,sl3Golden]))
  · have h := f _ r
    have b : (sl3H3*sl3W).val 0 0 = -(Complex.I * (Real.sqrt 15 : ℂ))/5 := by
      rw [SpecialLinearGroup.coe_mul,Matrix.mul_apply]
      simp [sl3H3,sl3W,sl3Golden,sl3Lambda2,Fin.sum_univ_succ,sl3Five_inv]
      linear_combination -(Complex.I * (Real.sqrt 15 : ℂ)) * sl3Five_sq / 25
    have s : (Real.sqrt 15 : ℂ)^2 = 15 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)
    rw [b,show 6 = 2*3 by decide,pow_mul,g5,pow_mul,div_pow _ _ 2,neg_sq,mul_pow,Complex.I_sq,s] at h
    norm_num at h

-- L の正規化群の元に左から L の元を掛けて H₁ と可換にできる。
theorem sl3LAdjust {g : SL3C} (hg : g ∈ normalizer (sl3L : Set SL3C)) :
    ∃ k ∈ sl3L, k*g*sl3H1 = sl3H1*(k*g) := by
  have := sl3FiniteCard sl3L_card (by decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have le : sl3H ≤ sl3L := le_sup_left
  have a : sl3H1 ∈ sl3L := le (subset_closure (by simp))
  obtain ⟨k,hk,i,hi,e⟩ := sl3SylowAction a (orderOf_eq_prime sl3H5 sl3H1_ne)
    (by rw [sl3L_card,show 1080 = 5 * 216 by decide,
      Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      (by decide : Nat.Prime 5).factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide)]) hg
  obtain ⟨j,h⟩ := sl3Row sl3Hdiag e 2
  have r : IsPrimitiveRoot (sl3Root 5) 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
  have m : i = 1 ∨ i = 4 := by
    fin_cases j
    · have z := r.pow_inj (by decide : 0 < 5) hi (by rw [pow_zero]; exact h)
      subst i
      rw [pow_zero,one_mul] at e
      exact (sl3H1_ne (mul_left_cancel (e.trans (mul_one _).symm))).elim
    · exact .inr (r.pow_inj (by decide : 4 < 5) hi h).symm
    · exact .inl (r.pow_inj (by decide : 1 < 5) hi (by rw [pow_one]; exact h)).symm
  rcases m with rfl|rfl
  · rw [pow_one] at e; exact ⟨k,hk,e⟩
  refine ⟨sl3MinusSwap*k,sl3L.mul_mem (le (subset_closure (by simp))) hk,?_⟩
  rw [mul_assoc sl3MinusSwap k g,mul_assoc sl3MinusSwap,e,← mul_assoc,← sl3Hreverse,mul_assoc]

-- L を正規化し H₁ と Q の両方と可換な元はスカラー行列である。
theorem sl3LScalar {g : SL3C} (hg : g ∈ normalizer (sl3L : Set SL3C))
    (x : g*sl3H1 = sl3H1*g) (q : g*sl3MinusSwap = sl3MinusSwap*g) : g ∈ sl3Center := by
  obtain ⟨a,ha⟩ := sl3DiagonalCentralizer sl3Hdiag sl3Hinj x
  have nz (i : Fin 3) : a i ≠ 0 := by
    intro e
    have bad := g.property
    rw [ha,det_diagonal,Finset.prod_eq_zero (Finset.mem_univ i) e] at bad
    exact zero_ne_one bad
  let f := MulAut.conj g
  have step (v : SL3C) (m : v ∈ sl3L) (e : v*sl3MinusSwap = sl3MinusSwap*v)
      (val : v.val 0 0 = (Real.sqrt 5 : ℂ)⁻¹) : f v = sl3H3 ∨ f v = sl3W := by
    apply sl3Lrow ((mem_normalizer_iff.mp hg v).mp m)
    · have h : f sl3MinusSwap = sl3MinusSwap := by
        rw [show f sl3MinusSwap = g*sl3MinusSwap*g⁻¹ from rfl,q,mul_inv_cancel_right]
      exact show f v*sl3MinusSwap = sl3MinusSwap*f v by
        simpa only [map_mul,h] using congrArg f e
    · have h : f v*g = g*v := by simp [f]
      have t := congrArg (fun u : SL3C => u.val 0 0) h
      simp only [SpecialLinearGroup.coe_mul,ha,mul_diagonal,diagonal_mul,val] at t
      exact mul_right_cancel₀ (nz 0) (t.trans (mul_comm _ _))
  have b : sl3H3 ∈ sl3L := (show sl3H ≤ sl3L from le_sup_left) (subset_closure (by simp))
  have w : sl3W ∈ sl3L :=
    (show closure ({sl3W} : Set SL3C) ≤ sl3L from le_sup_right) (subset_closure (by simp))
  have fixed : f sl3H3 = sl3H3 := by
    rcases step _ b sl3BQ (by simp [sl3H3,sl3Golden]) with h|h
    · exact h
    rcases step _ w sl3WQ (by simp [sl3W,sl3Golden]) with u|u
    · have h1 := congrArg (fun v : SL3C => v.val 0 1)
        (show g*sl3H3 = sl3W*g by rw [← h]; simp [f])
      have h2 := congrArg (fun v : SL3C => v.val 0 1)
        (show g*sl3W = sl3H3*g by rw [← u]; simp [f])
      simp only [SpecialLinearGroup.coe_mul,ha,diagonal_mul,mul_diagonal] at h1 h2
      have d : (Real.sqrt 5 : ℂ)⁻¹ ≠ 0 := by norm_num
      have a1 : a 0 = sl3Lambda1*a 1 := by
        apply mul_left_cancel₀ d
        simpa [sl3H3,sl3W,sl3Golden,mul_assoc,mul_comm,mul_left_comm] using h1
      have a2 : sl3Lambda1*a 0 = a 1 := by
        apply mul_left_cancel₀ d
        simpa [sl3H3,sl3W,sl3Golden,mul_assoc,mul_comm,mul_left_comm] using h2
      have bad : sl3Lambda1^2 = 1 := mul_right_cancel₀ (nz 1)
        (by rw [sq,mul_assoc,← a1,a2,one_mul])
      have im := congrArg Complex.im bad
      norm_num [sl3Lambda1,sq,Complex.mul_im] at im
      exfalso
      exact (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 15))) (by linear_combination -8 * im)
    · exact (sl3W_not_J ((f.injective (u.trans h.symm)).symm ▸
        (show sl3H3 ∈ sl3J from (show sl3H ≤ sl3J from le_sup_left)
          (subset_closure (by simp))))).elim
  have e : g*sl3H3 = sl3H3*g := by
    calc
      _ = f sl3H3*g := by simp [f]
      _ = _ := by rw [fixed]
  apply sl3ScalarDiag ha
  intro i
  have d : sl3H3.val 0 i ≠ 0 := by fin_cases i <;> norm_num [sl3H3,sl3Golden]
  have r := congrArg (fun v : SL3C => v.val 0 i) e
  simp only [SpecialLinearGroup.coe_mul,ha,diagonal_mul,mul_diagonal] at r
  exact mul_left_cancel₀ d (r.symm.trans (mul_comm _ _))

-- SL(3, ℂ) における L の正規化群は L 自身である。
theorem sl3LNormalizer : normalizer (sl3L : Set SL3C) = sl3L := by
  refine le_antisymm ?_ le_normalizer
  intro g hg
  obtain ⟨k,hk,e⟩ := sl3LAdjust hg
  let a := k*g
  have ha : a ∈ normalizer (sl3L : Set SL3C) :=
    (normalizer _).mul_mem (le_normalizer hk) hg
  have h : sl3H ≤ sl3L := le_sup_left
  have q : sl3MinusSwap ∈ sl3L := h (subset_closure (by simp))
  have x : sl3H1 ∈ sl3L := h (subset_closure (by simp))
  let f := MulAut.conj a
  have fx : f sl3H1 = sl3H1 := by
    change a*sl3H1*a⁻¹ = sl3H1
    rw [show a*sl3H1 = sl3H1*a from e,mul_inv_cancel_right]
  have eq : f sl3MinusSwap*sl3H1 = sl3H1⁻¹*f sl3MinusSwap := by
    have u := sl3Hpow_inv 1
    rw [pow_one] at u
    simpa only [map_mul,map_inv,fx] using congrArg f u
  obtain ⟨n,u⟩ := sl3LInvert (v := f sl3MinusSwap)
    ((mem_normalizer_iff.mp ha _).mp q) (by rw [← map_pow,sl3RelQ2,map_one]) eq
  have m : a*sl3MinusSwap = sl3H1^n*sl3MinusSwap*a := by rw [← u]; simp [f]
  have p := sl3L.pow_mem x (2*n)
  have r : sl3H1^(2*n)*a*sl3MinusSwap = sl3MinusSwap*(sl3H1^(2*n)*a) := by
    have pow : sl3H1^(2*n)*sl3H1^n = (sl3H1^(2*n))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add,← pow_add,show 2*n+n+2*n = 5*n by omega,pow_mul,sl3H5,one_pow]
    rw [mul_assoc,m,← mul_assoc sl3MinusSwap,sl3Hpow_inv,← pow]
    simp [mul_assoc]
  have s := sl3LScalar ((normalizer _).mul_mem (le_normalizer p) ha)
    (((Commute.refl sl3H1).pow_left _).mul_left (show Commute a sl3H1 from e)).eq r
  exact (sl3L.mul_mem_cancel_left hk).mp ((sl3L.mul_mem_cancel_left p).mp
    (sl3J_le_L ((show sl3Center ≤ sl3J from le_sup_right) s)))

end
