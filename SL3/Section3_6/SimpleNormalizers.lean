import SL3.Section3_5.CentralOrders
import SL3.Section3_6.SylowAction

/-! §3.6. 5次・7次巡回部分群への作用を固定した後、対角行列を調べる。
スカラー倍の自由度を残すと、H と I の正規化群は J と K となる。 -/
open Matrix Subgroup
noncomputable section

-- H を正規化し H₁ と可換な元は J に入る。
theorem sl3HCentral {g : SL3C} (hg : g ∈ normalizer (sl3H : Set SL3C))
    (e : g*sl3H1 = sl3H1*g) : g ∈ sl3J := by
  obtain ⟨a,ha⟩ := sl3DiagonalCentralizer sl3Hdiag sl3Hinj e
  have nz (i : Fin 3) : sl3H3.val 0 i ≠ 0 := by
    fin_cases i <;> norm_num [sl3H3,sl3Golden]
  have m := (mem_normalizer_iff.mp hg sl3H3).mp (subset_closure (by simp))
  rcases sl3Hcosets.2 _ m with h|⟨k,hk,i,_,eq⟩
  · obtain ⟨c,_,hc⟩ := sl3Hrow _ h g
    have u := hc 1
    rw [inv_mul_cancel_right,SpecialLinearGroup.coe_mul,ha,diagonal_mul,diagonal_apply_ne _ (by decide),
      mul_zero] at u
    have z := (mul_eq_zero.mp u).resolve_right (nz 1)
    have bad := g.property
    rw [ha,det_diagonal,Fin.prod_univ_succ,z,zero_mul] at bad
    exact (zero_ne_one bad).elim
  have comm : Commute g sl3H1 := e
  obtain ⟨b,hb⟩ := sl3DiagonalCentralizer sl3Hdiag sl3Hinj
    ((Commute.refl sl3H1).pow_left i |>.mul_left comm).eq
  obtain ⟨c,ne,hc⟩ := sl3Hrow _ hk sl3H3
  have r : g*sl3H3 = (k*sl3H3)*(sl3H1^i*g) := by
    rw [← mul_assoc, mul_assoc k,← eq,inv_mul_cancel_right]
  have val (j : Fin 3) : a 0 = c*b j := by
    have d := congrArg (fun v : SL3C => v.val 0 j) r
    change (g.val*sl3H3.val) 0 j = ((k*sl3H3).val * (sl3H1^i*g).val) 0 j at d
    rw [ha,hb,diagonal_mul,mul_diagonal,hc,mul_assoc,mul_comm (sl3H3.val 0 j),← mul_assoc] at d
    exact mul_right_cancel₀ (nz j) d
  have cn : c ≠ 0 := by rcases ne with rfl|rfl <;> norm_num
  have cent := sl3ScalarDiag hb (fun j => mul_left_cancel₀ cn ((val j).symm.trans (val 0)))
  have x : sl3H1 ∈ sl3J := (show sl3H ≤ sl3J from le_sup_left) (subset_closure (by simp))
  exact (sl3J.mul_mem_cancel_left (sl3J.pow_mem x i)).mp
    ((show sl3Center ≤ sl3J from le_sup_right) cent)

-- H の正規化群は J に含まれる。
theorem sl3HNormalizer : normalizer (sl3H : Set SL3C) ≤ sl3J := by
  intro g hg
  obtain ⟨k,hk,e⟩ := sl3HAdjust hg
  exact (sl3J.mul_mem_cancel_left ((show sl3H ≤ sl3J from le_sup_left) hk)).mp
    (sl3HCentral ((normalizer (sl3H : Set SL3C)).mul_mem (le_normalizer hk) hg) e)

-- I の元で I₁ をその二乗に共役するものは I₁ⁿ T の形を持つ。
theorem sl3IConjugateT {v : SL3C} (m : v ∈ sl3I) (e : v*sl3I1 = sl3I1^2*v) :
    ∃ n : ℕ, v = sl3I1^n*sl3T := by
  have x : sl3I1 ∈ sl3IPair := subset_closure (by simp)
  have y : sl3T ∈ sl3IPair := subset_closure (by simp)
  have vp : v ∈ sl3IPair := by
    rcases sl3Icosets.2 _ m with h|⟨k,hk,i,_,eq⟩
    · exact h
    have a : k*(sl3I2*sl3I1) = sl3I1^2*k*sl3I2 := by
      apply mul_right_cancel (b := sl3I1^i)
      rw [eq] at e
      simp only [mul_assoc,(Commute.refl sl3I1).pow_left i |>.eq] at e ⊢
      exact e
    have b : sl3I2*sl3I1*sl3I2 = k⁻¹*(sl3I1^2*k) := by
      apply mul_left_cancel (a := k)
      rw [← mul_assoc,a,mul_assoc _ sl3I2,← sq,sl3C2,mul_one,mul_inv_cancel_left]
    have u := sl3IPair.mul_mem (sl3IPair.inv_mem hk)
      (sl3IPair.mul_mem (sl3IPair.pow_mem x 2) hk)
    rw [← b,← pow_one sl3I1,sl3Iswap1] at u
    exact (sl3Ioutside ((sl3IPair.mul_mem_cancel_right (sl3IPair.pow_mem x 3)).mp
      ((sl3IPair.mul_mem_cancel_left
        (sl3IPair.mul_mem (sl3IPair.pow_mem x 3) (sl3IPair.pow_mem y 2))).mp u))).elim
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨i,hi,k,hk,rfl⟩ := sl3IPair_step.2.2 _ vp
  obtain ⟨n,_,rfl⟩ := sl3PowerRange sl3I7 sl3I1_ne hk
  rw [mul_assoc,← mul_assoc _ _ (sl3T^i),((Commute.refl sl3I1).pow_left 2 |>.pow_right n).eq,
    mul_assoc] at e
  have u := mul_left_cancel e
  interval_cases i
  · rw [pow_zero,one_mul,mul_one,sq] at u
    exact (sl3I1_ne (mul_right_cancel (u.symm.trans (one_mul _).symm))).elim
  · exact ⟨n,by rw [pow_one]⟩
  · have a : sl3T^2*sl3I1 = sl3I1^4*sl3T^2 := by
      rw [sq,mul_assoc,sl3Iflip,← mul_assoc,show sl3T*sl3I1^2 = sl3I1^4*sl3T by
        rw [sq,← mul_assoc,sl3Iflip,mul_assoc,sl3Iflip,← mul_assoc,← pow_add],mul_assoc]
    rw [a] at u
    have b := mul_right_cancel u
    have c : sl3I1^2 = 1 := mul_right_cancel (b := sl3I1^2)
      (by rw [← pow_add,b,one_mul])
    have d := orderOf_dvd_iff_pow_eq_one.mpr c
    rw [orderOf_eq_prime sl3I7 sl3I1_ne] at d
    exact (by decide : ¬ 7 ∣ 2) d |>.elim

-- I を正規化し I₁ と可換な元は K に入る。
theorem sl3ICentral {g : SL3C} (hg : g ∈ normalizer (sl3I : Set SL3C))
    (e : g*sl3I1 = sl3I1*g) : g ∈ sl3K := by
  have m := (mem_normalizer_iff.mp hg sl3T).mp (subset_closure (by simp))
  have ce : Commute g sl3I1 := e
  have r : g*sl3T*g⁻¹*sl3I1 = sl3I1^2*(g*sl3T*g⁻¹) := by
    rw [mul_assoc,ce.inv_left.eq,← mul_assoc,mul_assoc g sl3T,sl3Iflip,
      ← mul_assoc g, (ce.pow_right 2).eq,mul_assoc,mul_assoc,mul_assoc]
  obtain ⟨n,u⟩ := sl3IConjugateT m r
  let d := sl3I1^n*g
  have t : d*sl3T = sl3T*d := by
    have a : sl3T*sl3I1^n = (sl3I1^2)^n*sl3T := by
      clear d u
      induction n with
      | zero => simp
      | succ i ih => rw [pow_succ,← mul_assoc,ih,mul_assoc,sl3Iflip,← mul_assoc,← pow_succ]
    have q : g*sl3T = sl3I1^n*sl3T*g := by rw [← u,inv_mul_cancel_right]
    unfold d
    rw [mul_assoc,q,← mul_assoc sl3T,a,← pow_mul,two_mul,pow_add]
    simp [mul_assoc]
  obtain ⟨b,hb⟩ := sl3DiagonalCentralizer sl3Idiag sl3Iinj
    ((Commute.refl sl3I1).pow_left n |>.mul_left ce).eq
  have val (i j : Fin 3) (h : sl3T.val i j = 1) : b i = b j := by
    have v := congrArg (fun a : SL3C => a.val i j) t
    change (d.val * sl3T.val) i j = (sl3T.val * d.val) i j at v
    change d.val = diagonal b at hb
    rwa [hb,diagonal_mul,mul_diagonal,h,mul_one,one_mul] at v
  have cent := sl3ScalarDiag hb (by
    intro i
    fin_cases i
    · rfl
    · exact (val 0 1 rfl).symm
    · exact val 2 0 rfl)
  have x : sl3I1 ∈ sl3K := (show sl3I ≤ sl3K from le_sup_left) (subset_closure (by simp))
  exact (sl3K.mul_mem_cancel_left (sl3K.pow_mem x n)).mp
    ((show sl3Center ≤ sl3K from le_sup_right) cent)

-- I の正規化群は K に含まれる。
theorem sl3INormalizer : normalizer (sl3I : Set SL3C) ≤ sl3K := by
  intro g hg
  obtain ⟨k,hk,e⟩ := sl3IAdjust hg
  exact (sl3K.mul_mem_cancel_left ((show sl3I ≤ sl3K from le_sup_left) hk)).mp
    (sl3ICentral ((normalizer (sl3I : Set SL3C)).mul_mem (le_normalizer hk) hg) e)

end
