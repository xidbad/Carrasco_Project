import SL3.Section3_4.RepeatedPair
import SL3.Section3_4.SylowFilter
import SL3.Section3_4.ThreeSylow

/-! 完全群における巡回シロー3部分群の正規化群。 -/
open Subgroup MulAction
noncomputable section
variable {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]

-- 正規化群の共役作用の像は位数2。自己同型群の3部分は作用せず、転送により像は非自明。
theorem sl3ThreeIndex (z : sl3Scalars G = ⊥) (d : 3 ∣ Nat.card G) (P : Sylow 3 G) :
    (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) = 2 := by
  let H := P.toSubgroup
  let C := centralizer (P : Set G)
  let N := normalizer (P : Set G)
  have : IsCyclic H := sl3ThreeCyclic z H P.isPGroup
  have sub : H ≤ C := fun g hg => mem_centralizer_iff.mpr fun a ha =>
    congrArg Subtype.val (mul_comm' (⟨a,ha⟩ : H) ⟨g,hg⟩)
  have no : ¬ 3 ∣ C.relIndex N := fun t => P.not_dvd_index
    (t.trans ((relIndex_dvd_of_le_left N sub).trans (relIndex_dvd_index_of_le le_normalizer)))
  obtain ⟨k,hk⟩ := P.isPGroup.exists_card_eq
  have pos : 0 < k := by
    have e := P.dvd_card_of_dvd_card d
    by_contra! a
    rw [hk,show k = 0 by omega,pow_zero] at e; contradiction
  have key := Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective H.normalizerMonoidHom)
  rw [normalizerMonoidHom_ker,← index,← relIndex,IsCyclic.card_mulAut,
    show Nat.card H = 3^k from hk,Nat.totient_prime_pow Nat.prime_three pos] at key
  have dv : C.relIndex N ∣ 2 :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr no).symm.pow_right (k-1)).dvd_of_dvd_mul_left key
  exact (Nat.prime_two.eq_one_or_self_of_dvd _ dv).resolve_left
    (fun e => sl3NoncentralSylow P d (relIndex_eq_one.mp e))

-- 中心化群の指数はシロー3部分群の個数の2倍である。
theorem sl3ThreeCentralIndex (z : sl3Scalars G = ⊥) (d : 3 ∣ Nat.card G) (P : Sylow 3 G) :
    (centralizer (P : Set G)).index = 2 * Nat.card (Sylow 3 G) := by
  rw [← relIndex_mul_index (centralizer_le_normalizer (P : Set G)),sl3ThreeIndex z d,
    P.card_eq_index_normalizer]

-- 可換なシロー部分群はその中心化群に含まれる。
omit [Group.IsPerfect G] in
theorem sl3ThreeLe (z : sl3Scalars G = ⊥) (P : Sylow 3 G) :
    P.toSubgroup ≤ centralizer (P : Set G) := by
  have := sl3ThreeAbelian z P.toSubgroup P.isPGroup
  exact fun g hg => mem_centralizer_iff.mpr fun a ha =>
    congrArg Subtype.val (mul_comm' (⟨a,ha⟩ : P) ⟨g,hg⟩)

-- シロー3部分群が4の倍数個なら、位数6の元から中心化群に対合が生じ、16が群の位数を割る。
theorem sl3ThreeNoSix (z : sl3Scalars G = ⊥) (two : ¬ 16 ∣ Nat.card G)
    (four : 4 ∣ Nat.card (Sylow 3 G)) : ¬ sl3MixedSix G := by
  rintro ⟨g,hg,o,_⟩
  let x : G := ⟨g,hg⟩
  have ox := (orderOf_injective G.subtype G.subtype_injective x).symm.trans o
  have e : orderOf (x^2) = 3 := by rw [orderOf_pow' _ (by decide : 2 ≠ 0),ox]; decide
  obtain ⟨P,hp⟩ := (IsPGroup.of_card (show Nat.card (zpowers (x^2)) = 3^1 from
    (Nat.card_zpowers _).trans e)).exists_le_sylow
  let C := centralizer (P : Set G)
  have m : x ∈ C := mem_centralizer_iff.mpr fun y hy =>
    (sl3ThreeCommute z e (show Commute y (x^2) from
      mem_centralizer_iff.mp (sl3ThreeLe z P (hp (mem_zpowers _))) y hy) ((Commute.refl x).pow_right 2)).eq
  have a := C.orderOf_dvd_natCard m
  rw [ox] at a
  have d : 3 ∣ Nat.card G := ((by decide : 3 ∣ 6).trans a).trans C.card_subgroup_dvd_card
  have b := C.index_mul_card
  rw [show C.index = _ from sl3ThreeCentralIndex z d P] at b
  exact two ((Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 2 four) ((by decide : 2 ∣ 6).trans a)).trans b.dvd)

variable [IsSimpleGroup G]

-- シロー3部分群が28個のとき、中心化群の位数は5の倍数にならない。
-- そうなら位数5の元の正規化群の指数は56を割り、転送の条件に反する。
theorem sl3ThreeNoFive (z : sl3Scalars G = ⊥) (d : 3 ∣ Nat.card G)
    (n : Nat.card (Sylow 3 G) = 28) (no : ¬ 25 ∣ Nat.card G) (P : Sylow 3 G) :
    ¬ 5 ∣ Nat.card (centralizer (P : Set G)) := by
  let C := centralizer (P : Set G)
  have ci : C.index = 56 := by unfold C; rw [sl3ThreeCentralIndex z d,n]
  intro dvd
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 5 dvd
  have ox := (orderOf_injective C.subtype C.subtype_injective x).trans hx
  let H := zpowers (C.subtype x)
  have ch : Nat.card H = 5 := (Nat.card_zpowers _).trans ox
  have nd : ¬ 5 ∣ H.index := by
    intro v
    apply no
    rw [← H.card_mul_index,ch]; exact Nat.mul_dvd_mul_left 5 v
  let R := (IsPGroup.of_card (show Nat.card H = 5^1 from ch)).toSylow nd
  let N := normalizer (H : Set G)
  obtain ⟨y,oy⟩ := exists_prime_orderOf_dvd_card' 3 (P.dvd_card_of_dvd_card d)
  have e := (orderOf_injective P.toSubgroup.subtype P.toSubgroup.subtype_injective y).trans oy
  have sub : C ≤ centralizer (H : Set G) := by
    intro b hb
    have u : Commute y.val (C.subtype x) := mem_centralizer_iff.mp x.property _ y.property
    have v : Commute y.val b := mem_centralizer_iff.mp hb _ y.property
    have w := sl3ThreeCommute z e u.symm v.symm
    apply mem_centralizer_iff.mpr
    rintro _ ⟨k,rfl⟩
    exact (w.zpow_left k).eq
  have le : C ≤ N := sub.trans (centralizer_le_normalizer _)
  have div := index_dvd_of_le le
  rw [ci] at div
  have t := sl3SylowFilter (dvd.trans C.card_subgroup_dvd_card) R
  rw [R.card_eq_index_normalizer] at t
  have lo : 4 < N.index := t.1
  have rem : N.index % 5 = 1 := t.2.1
  have hi := Nat.le_of_dvd (by decide : 0 < 56) div
  have table : ∀ j : Fin 57, 4 < j.val → j.val % 5 = 1 → j.val ∣ 56 → j.val = 56 := by decide
  have eq : C = N := eq_of_le_of_card_ge le (by
    have b := N.index_mul_card
    have a := C.index_mul_card
    rw [ci] at a
    rw [show N.index = 56 from table ⟨_,Nat.lt_succ_of_le hi⟩ lo rem div] at b
    omega)
  have : IsCyclic R.toSubgroup := isCyclic_of_prime_card ch
  exact sl3NoncentralSylow R (dvd.trans C.card_subgroup_dvd_card) (eq.ge.trans sub)
end
