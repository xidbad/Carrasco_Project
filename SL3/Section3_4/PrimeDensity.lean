import SL3.Section3_4.PrimeOverlap

/-! 位数が p で割り切れる元の割合を、シロー部分群の中心化群から評価する。 -/
open Subgroup
noncomputable section

-- 位数が p の倍数となる元全体。
def sl3DivisibleElements (A : Type) [Group A] (p : ℕ) := {x : A | p ∣ orderOf x}

-- 可換群で位数が p の倍数でない元の部分群。
def sl3PrimeComplement (A : Type) [Group A] [IsMulCommutative A] (p : ℕ) [Fact p.Prime] :
    Subgroup A := by
  have pr := (Fact.out : p.Prime)
  exact {
    carrier := (sl3DivisibleElements A p)ᶜ
    one_mem' := by change ¬ p ∣ orderOf (1 : A); rw [orderOf_one]; exact pr.not_dvd_one
    mul_mem' := by
      intro x y hx hy
      change ¬ p ∣ orderOf (x*y)
      intro h
      have c : Commute x y := mul_comm' _ _
      exact (pr.dvd_mul.mp (h.trans c.orderOf_mul_dvd_mul_orderOf)).elim hx hy
    inv_mem' := by
      intro x hx
      change ¬ p ∣ orderOf x⁻¹
      rw [orderOf_inv]; exact hx }

-- 可換群では p で割り切れない位数をもつ元全体は指数が p の倍数の部分群となる。
theorem sl3AbelianDensity {A : Type} [Group A] [Finite A] [IsMulCommutative A]
    {p : ℕ} [Fact p.Prime] (d : p ∣ Nat.card A) :
    (p-1)*Nat.card A ≤ p*(sl3DivisibleElements A p).ncard := by
  have pr := (Fact.out : p.Prime)
  let B := sl3PrimeComplement A p
  have no : ¬ p ∣ Nat.card B := by
    intro h
    obtain ⟨x,o⟩ := exists_prime_orderOf_dvd_card' p h
    exact x.property ((orderOf_injective B.subtype B.subtype_injective x).trans o).symm.dvd
  have e := B.index_mul_card
  have t := Nat.le_of_dvd B.index_pos ((pr.dvd_mul.mp (e.symm ▸ d : p ∣ B.index*Nat.card B)).resolve_right no)
  have l := (Nat.mul_le_mul_right (Nat.card B) t).trans e.le
  have a := Set.ncard_add_ncard_compl (sl3DivisibleElements A p)
  have b : (sl3DivisibleElements A p).ncard + Nat.card B = Nat.card A := by
    rwa [show Nat.card B = (sl3DivisibleElements A p)ᶜ.ncard from Nat.card_coe_set_eq _]
  have u := congrArg (p * ·) b
  rw [mul_add] at u
  rw [Nat.sub_mul,one_mul]
  omega

variable {G : Subgroup SL3C} [Finite G] {p : ℕ} [Fact p.Prime]

-- 各中心化群の元を元の群に戻す写像。位数は変わらない。
def sl3DensityMap (p : ℕ) :
    (Σ P : Sylow p G, ↥(sl3DivisibleElements (centralizer (P : Set G)) p)) →
      ↥(sl3DivisibleElements G p) := fun ⟨P,x⟩ =>
  ⟨x.val.val,by
    let C := centralizer (P : Set G)
    change p ∣ orderOf (C.subtype x.val)
    rw [orderOf_injective _ C.subtype_injective]
    exact x.property⟩

-- 異なるシロー部分群の中心化群で数えた元は重複しない。
theorem sl3DensityMapInjective (r : sl3RegularPrime G p) :
    Function.Injective (sl3DensityMap (G:=G) p) := by
  let C (P : Sylow p G) := centralizer (P : Set G)
  rintro ⟨P,x⟩ ⟨Q,y⟩ h
  have e : x.val.val = y.val.val := congrArg Subtype.val h
  let g := x.val.val
  let k := orderOf g / p
  have o : orderOf (g^k) = p := orderOf_pow_orderOf_div (orderOf_pos g).ne' (show p ∣ orderOf g from (sl3DensityMap p ⟨P,x⟩).property)
  have a := sl3RegularInside P o ((C P).pow_mem x.val.property k)
  have b := sl3RegularInside Q o ((C Q).pow_mem (show g ∈ C Q by unfold g; rw [e]; exact y.val.property) k)
  have eq := sl3RegularIntersection r P Q a b (by
    intro u
    rw [u,orderOf_one] at o
    exact (Fact.out : p.Prime).ne_one o.symm)
  subst Q
  rw [show x = y from Subtype.ext (Subtype.ext e)]

-- 各シロー部分群の中心化群内で数えた元は、異なるシロー部分群では重複しない。
theorem sl3DensityInjection (r : sl3RegularPrime G p) :
    Nat.card (Σ P : Sylow p G, ↥(sl3DivisibleElements (centralizer (P : Set G)) p)) ≤
      (sl3DivisibleElements G p).ncard := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective _ (sl3DensityMapInjective r)

-- 共役作用の像の位数が高々 b なら、群の少なくとも (p−1)/(pb) が p の倍数の位数をもつ。
theorem sl3PrimeDensity (r : sl3RegularPrime G p) (d : p ∣ Nat.card G) (b : ℕ)
    (bound : ∀ P : Sylow p G, (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) ≤ b) :
    (p-1)*Nat.card G ≤ b*p*(sl3DivisibleElements G p).ncard := by
  classical
  let := Fintype.ofFinite (Sylow p G)
  let m := Nat.card (Sylow p G)
  have point (P : Sylow p G) : (p-1)*Nat.card G ≤
      m*(b*p*(sl3DivisibleElements (centralizer (P : Set G)) p).ncard) := by
    let C := centralizer (P : Set G)
    obtain ⟨x,o⟩ := exists_prime_orderOf_dvd_card' p (P.dvd_card_of_dvd_card d)
    have ox := (orderOf_injective P.toSubgroup.subtype P.toSubgroup.subtype_injective x).trans o
    have : IsMulCommutative C := IsMulCommutative.of_comm fun a b => Subtype.ext
      (r ox (Commute.symm (mem_centralizer_iff.mp a.property _ x.property))
        (Commute.symm (mem_centralizer_iff.mp b.property _ x.property))).eq
    have dx : p ∣ Nat.card C := ox.symm.dvd.trans (C.orderOf_dvd_natCard
      (sl3CentralOfRegular r P x.property ox (Commute.refl _)))
    have i : C.index ≤ b*m := by
      rw [← relIndex_mul_index (centralizer_le_normalizer (P : Set G)),← P.card_eq_index_normalizer]
      exact Nat.mul_le_mul_right _ (bound P)
    calc
      _ = C.index*((p-1)*Nat.card C) := by rw [mul_left_comm C.index,C.index_mul_card]
      _ ≤ (b*m)*(p*(sl3DivisibleElements C p).ncard) :=
        Nat.mul_le_mul i (sl3AbelianDensity dx)
      _ = _ := by unfold C; ring
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun P _ => point P)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
    ← Finset.mul_sum] at h
  have t := sl3DensityInjection r
  rw [Nat.card_sigma] at t
  exact (Nat.le_of_mul_le_mul_left h (Nat.card_pos (α:=Sylow p G))).trans (Nat.mul_le_mul_left _ t)

-- シロー部分群の個数が異なれば、対応する二つの集合は交わらない。
theorem sl3DensityDisjoint {q : ℕ} [Fact q.Prime] (r : sl3RegularPrime G p)
    (s : sl3RegularPrime G q) (ne : Nat.card (Sylow p G) ≠ Nat.card (Sylow q G)) :
    Disjoint (sl3DivisibleElements G p) (sl3DivisibleElements G q) :=
  Set.disjoint_left.mpr fun g a b => ne (sl3CommonOrderCount r s g a b)

local instance sl3DensityFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance sl3DensitySeven : Fact (Nat.Prime 7) := ⟨by decide⟩

-- 三集合の割合の下界 1/3、2/5、2/7 の和は1を超えるため、少なくとも二つの個数は一致する。
theorem sl3EqualCounts [Group.IsPerfect G] (hp : sl3Primitive G) (z : sl3Scalars G = ⊥)
    (d : 3 ∣ Nat.card G) (e : 5 ∣ Nat.card G) (f : 7 ∣ Nat.card G) :
    Nat.card (Sylow 3 G) = Nat.card (Sylow 5 G) ∨
    Nat.card (Sylow 3 G) = Nat.card (Sylow 7 G) ∨
    Nat.card (Sylow 5 G) = Nat.card (Sylow 7 G) := by
  by_contra! bad
  have r : sl3RegularPrime G 3 := sl3ThreeCommute z
  have s : sl3RegularPrime G 5 := sl3RegularOfDistinct (by decide) (sl3Theorem38Five hp)
  have t : sl3RegularPrime G 7 := sl3RegularOfDistinct (by decide) (sl3Theorem38Seven hp)
  have a := sl3PrimeDensity r d 2 (fun P => (sl3ThreeIndex z d P).le)
  have b := sl3PrimeDensity s e 2 (sl3FiveActionBound hp e)
  have c := sl3PrimeDensity t f 3 (fun P => by
    have := sl3PrimeCyclic hp (by decide : 5 ≤ 7) P.toSubgroup P.isPGroup
    exact sl3PrimeActionBound P f)
  have l := Set.ncard_le_card (sl3DivisibleElements G 3 ∪ sl3DivisibleElements G 5 ∪
    sl3DivisibleElements G 7)
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr
    ⟨sl3DensityDisjoint r t bad.2.1,sl3DensityDisjoint s t bad.2.2⟩),
    Set.ncard_union_eq (sl3DensityDisjoint r s bad.1)] at l
  have pos := Nat.card_pos (α:=G)
  omega
end
