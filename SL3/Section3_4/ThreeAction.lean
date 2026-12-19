import SL3.Section3_4.Below264
import SL3.Section3_4.ThreeNormalizer

/-! シロー3部分群が自分以外のシロー3部分群に推移的に作用する場合。 -/
open Subgroup MulAction
noncomputable section
variable {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G] [IsSimpleGroup G]

-- 10点上の正則な9点軌道があれば、P の中心化群の元は1点の像で決まる。
-- 群の位数は180となり、完全単純群の位数条件に反する。
theorem sl3ThreeNotTen (z : sl3Scalars G = ⊥) (P : Sylow 3 G)
    (c : Nat.card P.toSubgroup = 9) (n : Nat.card (Sylow 3 G) = 10) : False := by
  let C := centralizer (P : Set G)
  let X := Sylow 3 G
  have d : 3 ∣ Nat.card G := (show 3 ∣ Nat.card P.toSubgroup by rw [c]; decide).trans
    P.toSubgroup.card_subgroup_dvd_card
  have i : C.index = 20 := by unfold C; rw [sl3ThreeCentralIndex z d,n]
  have b : Nat.card C ≤ 9 := (sl3RegularCentralBound (sl3ThreeCommute z) P
    (by rw [n,c])).trans_eq c
  have l := card_le_of_le (sl3ThreeLe z P)
  rw [c] at l
  change 9 ≤ Nat.card C at l
  have t := C.index_mul_card
  rw [i] at t
  have h : Nat.card G = 180 := by omega
  rcases sl3Below264 (Γ:=G) (by omega) with a|a <;> omega

-- 28点のうち27点に正則に作用する場合、正規化群の対合は偶置換なので
-- P 以外にも2点以上を固定し、非自明な3元と可換になる。
omit [IsSimpleGroup G] in
theorem sl3ThreeNotRegular28 (z : sl3Scalars G = ⊥) (two : ¬ 16 ∣ Nat.card G)
    (div : 3 ∣ Nat.card G) (P : Sylow 3 G)
    (c : Nat.card P.toSubgroup = 27) (n : Nat.card (Sylow 3 G) = 28) : False := by
  let N := normalizer (P : Set G)
  have even : 2 ∣ Nat.card N := by
    have t := N.index_mul_card
    change (normalizer (P : Set G)).index * Nat.card N = _ at t
    rw [← P.card_eq_index_normalizer,n] at t
    have u := (centralizer (P : Set G)).index_mul_card
    rw [sl3ThreeCentralIndex z div,n] at u
    omega
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' 2 even
  let y := a.val
  have o : orderOf y = 2 := (orderOf_injective N.subtype N.subtype_injective a).trans ha
  let f := MulAction.toPermHom G (Sylow 3 G)
  let S := Function.fixedPoints (f y)
  have fixP : P ∈ S := Sylow.smul_eq_iff_mem_normalizer.mpr a.property
  have s := sl3EvenAction (X:=Sylow 3 G) o
  rw [n] at s
  change (-1 : ℤˣ)^((28-Nat.card S)/2) = 1 at s
  have big : 2 < S.ncard := by
    rw [← Nat.card_coe_set_eq]
    by_contra! h
    have l : 0 < Nat.card S := Nat.card_pos_iff.mpr ⟨⟨_,fixP⟩,inferInstance⟩
    interval_cases k : Nat.card S <;> revert s <;> decide
  have lo : 1 < (S \ {P}).ncard := by rw [Set.ncard_sdiff_singleton_of_mem fixP]; omega
  have many : ¬ (S \ {P}).ncard ≤ 1 := not_le.mpr lo
  rw [Set.ncard_le_one] at many
  push Not at many
  obtain ⟨Q,hQ,R,hR,ne⟩ := many
  obtain ⟨x,hx⟩ := sl3RegularTransitive (sl3ThreeCommute z) P (by rw [n,c]) Q R hQ.2 hR.2
  have inj := sl3RegularFree (sl3ThreeCommute z) P Q hQ.2
  have ny := mem_normalizer_iff.mp a.property
  have comm : y*x.val*y⁻¹ = x.val := by
    have v : y • Q = Q := hQ.1
    have w : y • R = R := hR.1
    have u : (y*x.val*y⁻¹) • Q = x.val • Q := by
      rw [mul_smul,inv_smul_eq_iff.mpr v.symm,mul_smul,show x.val • Q = R from hx,w]
    exact congrArg Subtype.val (inj (a₁:=⟨_,(ny _).mp x.property⟩) (a₂:=x) u)
  have nz : x.val ≠ 1 := by intro e; rw [e,one_smul] at hx; contradiction
  have : Nontrivial (zpowers x.val) := Finite.one_lt_card_iff_nontrivial.mp
    ((zpowers x.val).one_lt_card_iff_ne_bot.mpr (mt zpowers_eq_bot.mp nz))
  obtain ⟨u,ou⟩ := sl3OrderPrimeIn (P.isPGroup.of_injective
    (inclusion (zpowers_le.mpr x.property : zpowers x.val ≤ P.toSubgroup)) (inclusion_injective _))
  have e : orderOf u.val = 3 := (orderOf_injective (zpowers x.val).subtype (zpowers x.val).subtype_injective u).trans ou
  have t : Commute y u.val := by
    obtain ⟨k,hk⟩ := u.property
    rw [← hk]
    exact (show Commute y x.val from mul_inv_eq_iff_eq_mul.mp comm).zpow_right k
  have six : orderOf (y*u.val) = 6 := by
    rw [t.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [o,e]; decide),o,e]
  have m := (orderOf_injective G.subtype G.subtype_injective (y*u.val)).trans six
  apply sl3ThreeNoSix z two (by rw [n]; decide)
  refine ⟨_,(y*u.val).property,m,?_⟩
  intro h
  have w : (y*u.val)^2 ∈ sl3Scalars G := h
  rw [z,mem_bot,← orderOf_dvd_iff_pow_eq_one,six] at w
  contradiction
end
