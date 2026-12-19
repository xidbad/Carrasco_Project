import SL3.Section35.ProjectiveModels

/-! §§3.4.2, 3.5.2. I の正規部分群で割り、生成元の像の関係式から単純性を確認する。 -/
open Subgroup
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

set_option maxHeartbeats 800000 in
theorem sl3I_simple : IsSimpleGroup sl3I := by
  have := sl3FiniteCard sl3I_card (by decide)
  let a : sl3I := ⟨sl3I1,subset_closure (by simp)⟩
  let b : sl3I := ⟨sl3T,subset_closure (by simp)⟩
  let c : sl3I := ⟨sl3I2,subset_closure (by simp)⟩
  have : Nontrivial sl3I := ⟨a,1,fun h => sl3I1_ne (congrArg Subtype.val h)⟩
  constructor
  intro N hN
  let q := QuotientGroup.mk' N
  let x := q a
  let y := q b
  let z := q c
  have e0 : x^7 = 1 := by
    have r : a^7 = 1 := Subtype.ext sl3I7
    simpa only [map_mul,map_pow,map_one] using congrArg q r
  have e1 : y^3 = 1 := by
    have r : b^3 = 1 := Subtype.ext sl3RelT3
    simpa only [map_mul,map_pow,map_one] using congrArg q r
  have e2 : z^2 = 1 := by
    have r : c^2 = 1 := Subtype.ext sl3C2
    simpa only [map_mul,map_pow,map_one] using congrArg q r
  have e3 : y*x = x^2*y := by
    have r : b*a = a^2*b := Subtype.ext sl3Iflip
    simpa only [map_mul,map_pow,map_one] using congrArg q r
  have e4 : x*y = y*x^4 := by
    have r : a*b = b*a^4 := Subtype.ext sl3Ireverse
    simpa only [map_mul,map_pow,map_one] using congrArg q r
  have e5 : z*y = y^2*z := by
    have r : c*b = b^2*c := Subtype.ext sl3CT
    simpa only [map_mul,map_pow,map_one] using congrArg q r
  have e6 : z*x^1*z = x^3*y^2*(z*x^3) := by
    have r : c*a^1*c = a^3*b^2*(c*a^3) := Subtype.ext sl3Iswap1
    simpa only [map_mul,map_pow,map_one] using congrArg q r
  have e7 : z*x^2*z = x^5*(z*x^5) := by
    have r : c*a^2*c = a^5*(c*a^5) := Subtype.ext sl3Iswap2
    simpa only [map_mul,map_pow,map_one] using congrArg q r
  have e8 : z*x^3*z = x^1*y^1*(z*x^1) := by
    have r : c*a^3*c = a^1*b^1*(c*a^1) := Subtype.ext sl3Iswap3
    simpa only [map_mul,map_pow,map_one] using congrArg q r
  have e9 : z*x^4*z = x^6*y^1*(z*x^6) := by
    have r : c*a^4*c = a^6*b^1*(c*a^6) := Subtype.ext sl3Iswap4
    simpa only [map_mul,map_pow,map_one] using congrArg q r
  have e10 : z*x^5*z = x^2*(z*x^2) := by
    have r : c*a^5*c = a^2*(c*a^2) := Subtype.ext sl3Iswap5
    simpa only [map_mul,map_pow,map_one] using congrArg q r
  have e11 : z*x^6*z = x^4*y^2*(z*x^4) := by
    have r : c*a^6*c = a^4*b^2*(c*a^4) := Subtype.ext sl3Iswap6
    simpa only [map_mul,map_pow,map_one] using congrArg q r
  have yz : z = 1 → y = 1 := by
    intro h
    rw [h,one_mul,mul_one,sq] at e5
    exact mul_right_cancel (show y*y = 1*y by rw [← e5,one_mul])
  by_cases hx : x = 1
  · right
    have hz : z = 1 := by
      simpa [hx,e2,← sq] using e7.symm
    have hy := yz hz
    have le : sl3I ≤ N.map sl3I.subtype := by
      apply (closure_le _).mpr
      simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
      exact ⟨⟨a,(QuotientGroup.eq_one_iff a).mp hx,rfl⟩,
        ⟨b,(QuotientGroup.eq_one_iff b).mp hy,rfl⟩,
        ⟨c,(QuotientGroup.eq_one_iff c).mp hz,rfl⟩⟩
    apply N.eq_top_iff'.mpr
    intro g
    obtain ⟨k,hk,e⟩ := le g.property
    exact (show k = g from Subtype.ext e) ▸ hk
  left
  have ne : y*x ≠ x*y := by
    intro e
    rw [e3,sq] at e
    exact hx (mul_right_cancel (show x*x = 1*x by rw [mul_right_cancel e,one_mul]))
  have out : z ∉ sl3Pair x y := by
    intro m
    have h := sl3PairStep e0 hx e1 e3 ne
    have d := (sl3Pair x y).orderOf_dvd_natCard m
    rw [h.1,Nat.card_zpowers,orderOf_eq_prime e0 hx] at d
    have nz : z ≠ 1 := fun t => ne (by rw [yz t,mul_one,one_mul])
    rw [orderOf_eq_prime e2 nz] at d
    exact (by decide : ¬ 2 ∣ 3 * 7) d
  have h := sl3ISize e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ne out
  have d := (sl3Triple x y z).card_subgroup_dvd_card
  rw [h] at d
  have l := Nat.le_of_dvd Nat.card_pos d
  have eq := card_eq_card_quotient_mul_card_subgroup N
  rw [sl3I_card] at eq
  apply N.eq_bot_of_card_eq
  have pos : 0 < Nat.card N := Nat.card_pos
  have le := Nat.mul_le_mul_right (Nat.card N) l
  omega

theorem sl3IPerm_simple : IsSimpleGroup sl3IPerm := by
  have := sl3I_simple
  exact sl3IPermEquiv.symm.isSimpleGroup

theorem sl3KQuotient_simple : IsSimpleGroup (sl3K ⧸ sl3Scalars sl3K) := by
  have := sl3IPerm_simple
  exact sl3KQuotient.isSimpleGroup

end
