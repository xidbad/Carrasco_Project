import SL3.Section3_4.FiveRank
import SL3.Section3_4.ThreeAction

/-! §3.4　定理36の p = 3 の場合を使わず、9の倍数となる候補を504に絞る。 -/
open Subgroup
noncomputable section
variable {G : Subgroup SL3C} [Finite G]

-- 3以外の素数の指数を評価し、シロー3部分群の指数が 8・25・7 の積を割ることを示す。
theorem sl3ThreeIndexBound (P : Sylow 3 G)
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card G) (five : ¬ 125 ∣ Nat.card G) (seven : ¬ 49 ∣ Nat.card G) :
    P.toSubgroup.index ∣ 1400 := by
  let m := P.toSubgroup.index
  have pos : m ≠ 0 := P.toSubgroup.index_pos.ne'
  have d : m ∣ Nat.card G := P.toSubgroup.index_dvd_card
  have b (p k : ℕ) (pr : p.Prime) (no : ¬ p^(k+1) ∣ Nat.card G) (yes : p^k ∣ 1400) :
      m.factorization p ≤ Nat.factorization 1400 p :=
    (Nat.le_of_lt_succ (lt_of_not_ge (fun a =>
      no (((pr.pow_dvd_iff_le_factorization pos).mpr a).trans d)))).trans
      ((pr.pow_dvd_iff_le_factorization (by decide : 1400 ≠ 0)).mp yes)
  apply (Nat.factorization_le_iff_dvd pos (by decide)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases t : p ∣ m
    · have hi := bound p hp (t.trans d)
      interval_cases p <;> first
        | exact ((by decide : ¬ Nat.Prime _) hp).elim
        | exact (P.not_dvd_index t).elim
        | exact b 2 3 hp two (by decide)
        | exact b 5 2 hp five (by decide)
        | exact b 7 1 hp seven (by decide)
    rw [Nat.factorization_eq_zero_of_not_dvd t]; exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

variable [Group.IsPerfect G] [IsSimpleGroup G]

-- シロー3部分群が4の倍数個なら、重複固有値を持つ位数5の元を排除できる。
omit [IsSimpleGroup G] in
theorem sl3ThreeNoSquareFive (z : sl3Scalars G = ⊥) (hp : sl3Primitive G)
    (two : ¬ 16 ∣ Nat.card G) (no : ¬ sl3HasOrder G 25)
    (four : 4 ∣ Nat.card (Sylow 3 G)) : ¬ 25 ∣ Nat.card G := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact fun d => sl3Theorem38 hp (sl3ThreeNoSix z two four) 5 (by simp) (sl3SquareLarge d no)

-- 9が位数を割る場合、シロー3部分群の個数は10・28・100のいずれか。
-- 10と100を除き、28の場合は中心化群の位数を求めて504を得る。
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sl3NineForces504 (hp : sl3Primitive G) (z : sl3Scalars G = ⊥)
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card G) (no25 : ¬ sl3HasOrder G 25) (no49 : ¬ sl3HasOrder G 49)
    (nine : 9 ∣ Nat.card G) : Nat.card G = 504 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have seven : ¬ 49 ∣ Nat.card G := fun d => sl3Theorem38Seven hp (sl3SquareLarge (p:=7) d no49)
  let P : Sylow 3 G := Classical.arbitrary _
  let C := centralizer (P : Set G)
  let m := Nat.card (Sylow 3 G)
  have d := (by decide : 3 ∣ 9).trans nine
  have low : 4 < m := (sl3SylowFilter d P).1
  have a := sl3ThreeIndexBound P bound two (sl3No125 no25) seven
  have sub := sl3ThreeLe z P
  have ci : C.index = 2*m := sl3ThreeCentralIndex z d P
  have dv := (index_dvd_of_le sub).trans a
  rw [ci] at dv
  have dm : m ∣ 700 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dv
  have q : 9 ∣ Nat.card P.toSubgroup := P.pow_dvd_card_of_pow_dvd_card (n:=2) nine
  have cong : Nat.card P.toSubgroup ∣ m - 1 := sl3ThreeCount z P
  have table : ∀ j : Fin 701, 4 < j.val → j.val ∣ 700 → 9 ∣ j.val - 1 →
      j.val = 10 ∨ j.val = 28 ∨ j.val = 100 := by decide
  rcases table ⟨m,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dm)⟩ low dm (q.trans cong) with h|h|h
  · change m = 10 at h
    rw [h] at cong
    exact (sl3ThreeNotTen z P (Nat.dvd_antisymm cong q) h).elim
  · change m = 28 at h
    have no := sl3ThreeNoSquareFive z hp two no25 (by change 4 ∣ m; rw [h]; decide)
    have nf : ¬ 5 ∣ Nat.card C := sl3ThreeNoFive z d h no P
    have r := P.toSubgroup.relIndex_mul_card C
    rw [inf_eq_left.mpr sub] at r
    have b : P.toSubgroup.relIndex C ∣ 25 := by
      have t := relIndex_mul_index sub
      rw [ci,h] at t
      apply Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2*28)
      rw [t]; exact a
    have one : P.toSubgroup.relIndex C = 1 := by
      have k : ¬ 5 ∣ P.toSubgroup.relIndex C := fun v => nf (by rw [← r]; exact dvd_mul_of_dvd_left v _)
      exact Nat.eq_one_of_dvd_coprimes
        ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr k |>.symm.pow_right 2)
        dvd_rfl b
    rw [one,one_mul] at r
    rw [h] at cong
    have small := Nat.le_of_dvd (by decide : 0 < 28-1) cong
    have card : Nat.card P.toSubgroup = 9 ∨ Nat.card P.toSubgroup = 27 := by
      have lo := Nat.le_of_dvd Nat.card_pos q
      have e : Nat.card P.toSubgroup = 9 ∨ Nat.card P.toSubgroup = 18 ∨ Nat.card P.toSubgroup = 27 := by omega
      rcases e with e|e|e
      · exact .inl e
      · rw [e] at cong; contradiction
      · exact .inr e
    rcases card with e|e
    · rw [← C.index_mul_card,ci,h,← r,e]
    exact (sl3ThreeNotRegular28 z two d P e h).elim
  · change m = 100 at h
    have no := sl3ThreeNoSquareFive z hp two no25 (by change 4 ∣ m; rw [h]; decide)
    apply False.elim
    apply no
    rw [← C.index_mul_card,ci,h]
    exact dvd_mul_of_dvd_left (by decide) _
end
