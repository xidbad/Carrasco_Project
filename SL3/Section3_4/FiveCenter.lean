import SL3.Section3_4.NineWeight

/-! シロー5部分群の中心化群におけるスカラー以外の元の制限。 -/
open Subgroup
open scoped Classical
noncomputable section
variable {G : Subgroup SL3C} [Finite G]
local instance sl3PrimeFiveCenter : Fact (Nat.Prime 5) := ⟨by decide⟩

-- 少なくとも一つのシロー5部分群の中心化群では、5と互いに素な位数の元はすべてスカラーである。
theorem sl3FiveScalarComplement (hp : sl3Primitive G) (d : 5 ∣ Nat.card G) :
    ∃ P : Sylow 5 G, ∀ y : centralizer (P : Set G), ¬ 5 ∣ orderOf y → y.val.val ∈ sl3Center := by
  let := Fintype.ofFinite G
  by_contra! h
  have reg : sl3RegularPrime G 5 := sl3RegularOfDistinct (by decide) (sl3Theorem38Five hp)
  have t := sl3WeightedDensityOfPart reg d 5 2 (by norm_num) (by
    intro P C eq ab fin dx
    subst C
    obtain ⟨y,ny,ns⟩ := h P
    simpa using sl3TracePartFive _ dx y ns ny) (sl3FiveActionBound hp d)
  push_cast at t
  linarith only [t,sl3PrimeStrict (p:=5) hp]

-- スカラー以外の元の位数がすべて5の倍数なら、中心化群の位数は2でも9でも割り切れない。
theorem sl3FiveSmallParts (C : Subgroup G)
    (h : ∀ y : C, ¬ 5 ∣ orderOf y → y.val.val ∈ sl3Center) :
    ¬ 2 ∣ Nat.card C ∧ ¬ 9 ∣ Nat.card C := by
  have := sl3FiniteCard sl3Center_card (by decide)
  constructor
  · intro d
    obtain ⟨y,o⟩ := exists_prime_orderOf_dvd_card' 2 d
    have t := sl3Center.orderOf_dvd_natCard (h y (by rw [o]; decide))
    have e := (orderOf_injective (G.subtype.comp C.subtype)
      (G.subtype_injective.comp C.subtype_injective) y).trans o
    change orderOf y.val.val = 2 at e
    rw [sl3Center_card,e] at t
    contradiction
  intro d
  obtain ⟨D,c,le⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_three C
    (show 3^2 ∣ Nat.card C from d)
  have m (y : D) : y.val.val ∈ sl3Center := by
    apply h (⟨y.val,le y.property⟩ : C)
    rw [← orderOf_injective C.subtype C.subtype_injective]
    have t := D.orderOf_dvd_natCard y.property
    rw [c] at t
    exact fun a => (by decide : ¬ 5 ∣ 3^2) (a.trans t)
  let f : D → sl3Center := fun y => ⟨y.val.val,m y⟩
  have t := Nat.card_le_card_of_injective f (by
    intro a b e
    exact Subtype.ext (Subtype.ext (congrArg (fun u : sl3Center => u.val) e)))
  rw [sl3Center_card,c] at t
  contradiction

-- 完全群の位数が偶数なら、左正則作用で対合は偶置換になるため位数は4の倍数である。
theorem sl3FourOfEven {A : Type} [Group A] [Finite A] [Group.IsPerfect A]
    (d : 2 ∣ Nat.card A) : 4 ∣ Nat.card A := by
  obtain ⟨x,o⟩ := exists_prime_orderOf_dvd_card' 2 d
  have s := sl3EvenAction (X:=A) o
  have e : Function.fixedPoints (MulAction.toPermHom A A x) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro y h
    have t : x*y = y := h
    have u : x = 1 := mul_right_cancel (t.trans (one_mul y).symm)
    rw [u,orderOf_one] at o
    contradiction
  rw [e,Nat.card_coe_set_eq,Set.ncard_empty,Nat.sub_zero] at s
  by_contra h
  have l : Nat.card A / 2 = 2*(Nat.card A / 4)+1 := by omega
  rw [l,pow_succ,pow_mul] at s
  norm_num at s

-- 位数27の元がなく、16が位数を割らない完全原始群では、81と5は同時に位数を割らない。
theorem sl3No405 [Group.IsPerfect G] (hp : sl3Primitive G) (two : ¬ 16 ∣ Nat.card G)
    (no : ¬ sl3HasOrder G 27) (a : 81 ∣ Nat.card G) : ¬ 5 ∣ Nat.card G := by
  intro d
  obtain ⟨P,h⟩ := sl3FiveScalarComplement hp d
  let C := centralizer (P : Set G)
  let N := normalizer (P : Set G)
  let v := Nat.card (Sylow 5 G)
  obtain ⟨odd,small⟩ := sl3FiveSmallParts C h
  have : IsCyclic P.toSubgroup := sl3PrimeCyclic hp (by decide : 5 ≤ 5) _ P.isPGroup
  have lo : C.relIndex N ≠ 1 := fun e => sl3NoncentralSylow P d (relIndex_eq_one.mp e)
  have hi : C.relIndex N ≤ 2 := sl3FiveActionBound hp d P
  have pos : 0 < C.relIndex N := (C.subgroupOf N).index_pos
  have eq : C.relIndex N = 2 := by omega
  have e : Nat.card C * (2*v) = Nat.card G := by
    unfold v
    rw [P.card_eq_index_normalizer,← eq,relIndex_mul_index (show C ≤ N from
      centralizer_le_normalizer _),C.card_mul_index]
  have even : 2 ∣ Nat.card G := by rw [← e]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have four := sl3FourOfEven even
  rw [← e,mul_left_comm] at four
  have ev : 2 ∣ v := (Nat.prime_two.dvd_mul.mp
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) four : 2 ∣ Nat.card C*v)).resolve_left odd
  have tri : 27 ∣ v := by
    have t : 81 ∣ Nat.card C*v := (by decide : Nat.Coprime 81 2).dvd_of_dvd_mul_left
      (by rw [mul_left_comm,e]; exact a)
    by_cases c : 3 ∣ Nat.card C
    · obtain ⟨m,hm⟩ := c
      have ne : ¬ 3 ∣ m := fun u => small (by rw [hm]; exact Nat.mul_dvd_mul_left 3 u)
      rw [hm,mul_assoc] at t
      exact ((Nat.prime_three.coprime_iff_not_dvd.mpr ne).pow_left 3).dvd_of_dvd_mul_left
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) t)
    exact (by decide : 27 ∣ 81).trans
      (((Nat.prime_three.coprime_iff_not_dvd.mpr c).pow_left 4).dvd_of_dvd_mul_left t)
  have r := sl3RegularCount (sl3RegularOfDistinct (by decide) (sl3Theorem38Five hp)) P
  have pv : 5 ∣ v-1 := (P.dvd_card_of_dvd_card d).trans r
  have t : (Nat.card G).factorization 3 ≤ 5 := Nat.le_of_lt_succ
    (lt_of_not_ge (mt (Nat.prime_three.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr
      (fun b => no (sl3Order27Of729 b))))
  have total := sl3SharedOrder hp (by decide : 5 ≤ 5) d two t
  have vp : 0 < v := Nat.card_pos
  have co : v.Coprime (v-1) := (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
  have u : 2*v ∣ Nat.card G := by rw [← e]; exact dvd_mul_left _ _
  have dv : v ∣ 972 := co.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    (by rw [← mul_assoc]; exact u.trans total))
  have k : 54 ∣ v := (by decide : Nat.Coprime 2 27).mul_dvd_of_dvd_of_dvd ev tri
  obtain ⟨j,hj⟩ := k
  rw [hj] at dv pv
  have l : j ∣ 18 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 54) dv
  have b := Nat.le_of_dvd (by decide : 0 < 18) l
  interval_cases j <;> contradiction
end
