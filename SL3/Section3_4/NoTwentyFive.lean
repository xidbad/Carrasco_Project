import SL3.Section3_4.PrimeDensity

/-! 位数の素因数が7以下で2部分が高々8の場合の単純群から25を排除する。 -/
open Subgroup
noncomputable section

-- 3、5、7 のうち二つに対応するシロー部分群の個数 u が等しいとする。
-- 残りの素数を r とすると、u は 8 r^k の約数で1024以下となり、合同条件に反する。
theorem sl3ImpossibleCounts {u v a b r k D : ℕ}
    (pr : r.Prime) (cases : (r = 3 ∧ D = 175) ∨ (r = 5 ∧ D = 21) ∨ (r = 7 ∧ D = 75))
    (hu : 4 < u) (hv : 4 < v) (co : Nat.Coprime a b)
    (ra : a ∣ u-1) (rb : b ∣ u-1) (rv : r^k ∣ v-1) (lo : D ∣ a*b)
    (du : u ∣ 8*(a*b*r^k)) (dv : v ∣ 8*(a*b*r^k)) : False := by
  have ru := co.mul_dvd_of_dvd_of_dvd ra rb
  have cop (x y : ℕ) (h : 4 < x) (d : y ∣ x-1) : Nat.Coprime x y :=
    Nat.Coprime.of_dvd_right d ((Nat.coprime_self_sub_right (by omega : 1 ≤ x)).mpr (by simp))
  have mu : u ∣ 8*r^k := (cop u _ hu ru).dvd_of_dvd_mul_right (by
    rw [mul_assoc,mul_comm (r^k)]; exact du)
  have mv : v ∣ 8*(a*b) := (cop v _ hv rv).dvd_of_dvd_mul_right (by rw [mul_assoc]; exact dv)
  have small := sl3CountsSmallGeneral (x:=8) (y:=8) (by decide) hu hv mu mv ru rv
  have m := Nat.le_of_dvd (show 0 < 8*r^k from Nat.mul_pos (by decide) (pow_pos pr.pos _)) mu
  have n := Nat.le_of_dvd (show 0 < v-1 by omega) rv
  have top : u ≤ 1024 := by omega
  obtain ⟨j,_,t,ht,e⟩ := sl3SplitPower pr mu
  have upper : r^j ≤ 1024 := (Nat.le_of_dvd (by omega : 0 < u)
    (show r^j ∣ u by rw [e]; exact dvd_mul_left _ _)).trans top
  have l : j < 7 := by
    by_contra! h
    have bnd := (Nat.pow_le_pow_right pr.pos h).trans upper
    rcases cases with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num at bnd
  have tab : ∀ i : Fin 7, ∀ s : Fin 9, s.val ∣ 8 → 4 < s.val*r^i.val →
      s.val*r^i.val ≤ 1024 → ¬ D ∣ s.val*r^i.val-1 := by
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have w := lo.trans ru
  have := Nat.le_of_dvd (by decide : 0 < 8) ht
  rw [e] at hu top w
  exact tab ⟨j,l⟩ ⟨t,by omega⟩ ht hu top w

local instance sl3No25Five : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance sl3No25Seven : Fact (Nat.Prime 7) := ⟨by decide⟩
variable {G : Subgroup SL3C} [Finite G] [IsSimpleGroup G] [Group.IsPerfect G]

-- 2部分の上界と各奇素数のシロー部分群の位数の積で群の位数を抑える。
omit [IsSimpleGroup G] [Group.IsPerfect G] in
theorem sl3OddParts (P : Sylow 3 G) (Q : Sylow 5 G) (R : Sylow 7 G)
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card G) :
    Nat.card G ∣ 8 * (Nat.card P.toSubgroup * Nat.card Q.toSubgroup * Nat.card R.toSubgroup) := by
  let n := Nat.card G
  let m := 8 * (Nat.card P.toSubgroup * Nat.card Q.toSubgroup * Nat.card R.toSubgroup)
  have pos : n ≠ 0 := Nat.card_pos.ne'
  have pm : m ≠ 0 := by
    unfold m
    have := Nat.card_pos (α:=P.toSubgroup)
    have := Nat.card_pos (α:=Q.toSubgroup)
    have := Nat.card_pos (α:=R.toSubgroup)
    positivity
  have pow (p : ℕ) [Fact p.Prime] (S : Sylow p G) (a : Nat.card S.toSubgroup ∣ m) :
      n.factorization p ≤ m.factorization p :=
    ((Fact.out : p.Prime).pow_dvd_iff_le_factorization pm).mp
      ((S.pow_dvd_card_of_pow_dvd_card ((Fact.out : p.Prime).pow_dvd_iff_le_factorization pos |>.mpr le_rfl)).trans a)
  have lim : n.factorization 2 ≤ 3 := Nat.le_of_lt_succ
    (lt_of_not_ge (mt (Nat.prime_two.pow_dvd_iff_le_factorization pos).mpr two))
  apply (Nat.factorization_le_iff_dvd pos pm).mp
  intro p
  by_cases hp : p.Prime
  · by_cases a : p ∣ n
    · have hi := bound p hp a
      have choices : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
        interval_cases p <;> first | decide | contradiction
      rcases choices with rfl|rfl|rfl|rfl
      · exact lim.trans ((Nat.prime_two.pow_dvd_iff_le_factorization pm).mp (dvd_mul_right 8 _))
      · exact pow 3 P (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
      · exact pow 5 Q (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      exact pow 7 R (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    rw [Nat.factorization_eq_zero_of_not_dvd a]; exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

-- 完全単純原始群の位数は、素因数が7以下かつ16の倍数でなければ25の倍数にならない。
theorem sl3SimpleNo25 (hp : sl3Primitive G) (z : sl3Scalars G = ⊥)
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card G) : ¬ 25 ∣ Nat.card G := by
  intro d
  have both := sl3FiveRequires21 hp z bound two d
  have d3 := (by decide : 3 ∣ 21).trans both
  have d5 := (by decide : 5 ∣ 25).trans d
  have d7 := (by decide : 7 ∣ 21).trans both
  let P : Sylow 3 G := Classical.arbitrary _
  let Q : Sylow 5 G := Classical.arbitrary _
  let R : Sylow 7 G := Classical.arbitrary _
  have h3 := (sl3SylowFilter d3 P).1
  have h5 := (sl3SylowFilter d5 Q).1
  have h7 := (sl3SylowFilter d7 R).1
  have r3 := sl3ThreeCount z P
  have r5 := sl3RegularCount (sl3RegularOfDistinct (by decide : 0 < 5) (sl3Theorem38Five hp)) Q
  have r7 := sl3RegularCount (sl3RegularOfDistinct (by decide : 0 < 7) (sl3Theorem38Seven hp)) R
  have a := P.dvd_card_of_dvd_card d3
  have b := Q.pow_dvd_card_of_pow_dvd_card (show 5^2 ∣ Nat.card G from d)
  have c := R.dvd_card_of_dvd_card d7
  have total := sl3OddParts P Q R bound two
  have u := (P.card_dvd_index.trans P.toSubgroup.index_dvd_card).trans total
  have v := (Q.card_dvd_index.trans Q.toSubgroup.index_dvd_card).trans total
  have w := (R.card_dvd_index.trans R.toSubgroup.index_dvd_card).trans total
  obtain ⟨i,hi⟩ := P.isPGroup.exists_card_eq
  obtain ⟨j,hj⟩ := Q.isPGroup.exists_card_eq
  obtain ⟨k,hk⟩ := R.isPGroup.exists_card_eq
  rw [hi,hj,hk] at u v w
  rw [hi] at r3 a
  rw [hj] at r5 b
  rw [hk] at r7 c
  rcases sl3EqualCounts hp z d3 d5 d7 with eq|eq|eq
  · rw [← eq] at r5
    exact sl3ImpossibleCounts (D:=75) (by decide : Nat.Prime 7) (.inr (.inr ⟨rfl,rfl⟩))
      h3 h7 ((by decide : Nat.Coprime 3 5).pow i j) r3 r5 r7 (Nat.mul_dvd_mul a b) u w
  · rw [← eq] at r7
    rw [mul_right_comm (3^i) (5^j) (7^k)] at u v
    exact sl3ImpossibleCounts (D:=21) (by decide : Nat.Prime 5) (.inr (.inl ⟨rfl,rfl⟩))
      h3 h5 ((by decide : Nat.Coprime 3 7).pow i k) r3 r7 r5 (Nat.mul_dvd_mul a c) u v
  rw [← eq] at r7
  rw [mul_assoc (3^i),mul_comm (3^i)] at v u
  exact sl3ImpossibleCounts (D:=175) Nat.prime_three (.inl ⟨rfl,rfl⟩)
    h5 h3 ((by decide : Nat.Coprime 5 7).pow j k) r5 r7 r3 (Nat.mul_dvd_mul b c) v u
end
