import SL3.Section3_4.PrimeDistinct

/-! 位数が25の倍数なら3と7がともに現れることをシロー部分群の個数から導く。 -/
open Subgroup
noncomputable section
local instance sl3FiveSylowPrime : Fact (Nat.Prime 5) := ⟨by decide⟩

-- q 部分が1024以下なら、8 q^i の約数のうち25で割って1余るのは1だけである。
theorem sl3FiveCountSmall {q i v : ℕ} (hq : q = 3 ∨ q = 7) (pr : q.Prime)
    (lo : 4 < v) (dv : v ∣ 8*q^i) (rv : 25 ∣ v-1) (hi : q^i ≤ 1024) : False := by
  obtain ⟨k,hk,t,ht,e⟩ := sl3SplitPower pr dv
  have a := (Nat.pow_le_pow_right pr.pos hk).trans hi
  have b := Nat.le_of_dvd (by decide : 0 < 8) ht
  have c : k < 7 := by
    by_contra! h
    have d := (Nat.pow_le_pow_right pr.pos h).trans a
    rcases hq with rfl|rfl <;> norm_num at d
  have tab : ∀ j : Fin 7, q^j.val ≤ 1024 → ∀ s : Fin 9, s.val ∣ 8 →
      4 < s.val*q^j.val → ¬ 25 ∣ s.val*q^j.val-1 := by
    rcases hq with rfl|rfl <;> decide
  rw [e] at lo rv
  exact tab ⟨k,c⟩ a ⟨t,by omega⟩ ht lo rv

-- 他の奇素因数が q 一つだけなら、シロー5部分群の位数は25未満である。
theorem sl3FiveOther {G : Subgroup SL3C} [Finite G] [IsSimpleGroup G] [Group.IsPerfect G]
    {q : ℕ} [Fact q.Prime] (hq : q = 3 ∨ q = 7)
    (r : sl3RegularPrime G q) (s : sl3RegularPrime G 5)
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 5 ∨ p = q)
    (two : ¬ 16 ∣ Nat.card G) : ¬ 25 ∣ Nat.card G := by
  intro d
  let P : Sylow q G := Classical.arbitrary _
  let Q : Sylow 5 G := Classical.arbitrary _
  let n := Nat.card G
  let m := 8 * (Nat.card P.toSubgroup * Nat.card Q.toSubgroup)
  have pos : n ≠ 0 := Nat.card_pos.ne'
  have pm : m ≠ 0 := by
    unfold m
    have := Nat.card_pos (α:=P.toSubgroup)
    have := Nat.card_pos (α:=Q.toSubgroup)
    positivity
  have pow (p : ℕ) [Fact p.Prime] (R : Sylow p G) (a : Nat.card R.toSubgroup ∣ m) :
      n.factorization p ≤ m.factorization p :=
    ((Fact.out : p.Prime).pow_dvd_iff_le_factorization pm).mp
      ((R.pow_dvd_card_of_pow_dvd_card ((Fact.out : p.Prime).pow_dvd_iff_le_factorization pos |>.mpr le_rfl)).trans a)
  have t : n ∣ m := by
    apply (Nat.factorization_le_iff_dvd pos pm).mp
    intro p
    by_cases hp : p.Prime
    · by_cases a : p ∣ n
      · rcases bound p hp a with rfl|rfl|e
        · have h : n.factorization 2 ≤ 3 := Nat.le_of_lt_succ
            (lt_of_not_ge (mt (Nat.prime_two.pow_dvd_iff_le_factorization pos).mpr two))
          exact h.trans ((Nat.prime_two.pow_dvd_iff_le_factorization pm).mp (dvd_mul_right 8 _))
        · exact pow 5 Q (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
        rw [e]
        exact pow q P (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      rw [Nat.factorization_eq_zero_of_not_dvd a]; exact Nat.zero_le _
    rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  obtain ⟨i,hi⟩ := P.isPGroup.exists_card_eq
  let u := Nat.card (Sylow q G)
  let v := Nat.card (Sylow 5 G)
  have du : u ∣ 8*Nat.card Q.toSubgroup := by
    apply P.card_dvd_index.trans
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.card_pos (α:=P.toSubgroup))
    rw [P.toSubgroup.card_mul_index,mul_left_comm]
    exact t
  have dv : v ∣ 8*q^i := by
    apply Q.card_dvd_index.trans
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.card_pos (α:=Q.toSubgroup))
    rw [Q.toSubgroup.index_mul_card,← hi,mul_assoc]
    exact t
  have ru : q^i ∣ u-1 := by rw [← hi]; exact sl3RegularCount r P
  have rv : Nat.card Q.toSubgroup ∣ v-1 := sl3RegularCount s Q
  have hv : 4 < v := (sl3SylowFilter ((by decide : 5 ∣ 25).trans d) Q).1
  apply sl3FiveCountSmall hq Fact.out hv dv ((Q.pow_dvd_card_of_pow_dvd_card
    (show 5^2 ∣ Nat.card G from d)).trans rv)
  by_cases h : q ∣ Nat.card G
  · have hu : 4 < u := (sl3SylowFilter h P).1
    have a := Nat.le_of_dvd (show 0 < u-1 by omega) ru
    have b := Nat.le_of_dvd (show 0 < v-1 by omega) rv
    have c := Nat.le_of_dvd (show 0 < 8 * Nat.card Q.toSubgroup from Nat.mul_pos (by decide) Nat.card_pos) du
    rcases sl3CountsSmallGeneral (x:=8) (y:=8) (by decide) hu hv du dv ru rv with l|l <;> omega
  have e : i = 0 := by
    by_contra bad
    exact h ((dvd_pow_self q bad).trans (hi ▸ P.toSubgroup.card_subgroup_dvd_card))
  rw [e,pow_zero]; decide

-- 25 が群の位数を割る場合、3 と 7 はともに群の位数を割る。
theorem sl3FiveRequires21 {G : Subgroup SL3C} [Finite G] [IsSimpleGroup G] [Group.IsPerfect G]
    (hp : sl3Primitive G) (z : sl3Scalars G = ⊥)
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card G) (d : 25 ∣ Nat.card G) : 21 ∣ Nat.card G := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have s : sl3RegularPrime G 5 := sl3RegularOfDistinct (by decide : 0 < 5) (sl3Theorem38Five hp)
  have t : sl3RegularPrime G 7 := sl3RegularOfDistinct (by decide : 0 < 7) (sl3Theorem38Seven hp)
  apply (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd
  · by_contra h
    refine sl3FiveOther (.inr rfl) t s ?_ two d
    intro p pr m
    have := bound p pr m
    interval_cases p <;> first | decide | contradiction
  by_contra h
  refine sl3FiveOther (.inl rfl) (sl3ThreeCommute z) s ?_ two d
  intro p pr m
  have := bound p pr m
  interval_cases p <;> first | decide | contradiction
end
