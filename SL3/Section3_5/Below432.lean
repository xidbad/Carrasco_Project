import SL3.Section3_4.Below264
import SL3.Section3_4.PrimeAction
import SL3.Section3_5.ColeSylow

/-! 264以上432未満の完全単純群の位数判定。 -/
open Subgroup
noncomputable section

-- 264と336では、シロー部分群の個数がそれぞれ12と8になり、正規化群の偶数位数と矛盾する。
private theorem sl3RejectPrimeAction {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    [Group.IsPerfect Γ] (p : ℕ) (pr : p.Prime) (cases : p = 7 ∨ p = 11)
    (c : (p = 7 ∧ Nat.card Γ = 336) ∨ (p = 11 ∧ Nat.card Γ = 264)) : False := by
  have : Fact p.Prime := ⟨pr⟩
  let P : Sylow p Γ := Classical.arbitrary _
  have d : p ∣ Nat.card Γ := by rcases c with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rw [h] <;> decide
  have cp : Nat.card P.toSubgroup = p := (sl3ColeCard (k:=1) P (by rwa [pow_one])
    (by rcases c with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rw [h] <;> decide)).trans (pow_one p)
  have t := sl3SylowFilter d P
  have n : Nat.card (Sylow p Γ) = p+1 := by
    have l := t.2.2.2.1
    rcases c with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rw [h] at t l
    · have table : ∀ i : Fin 48, sl3SylowTest 336 7 i.val → i.val = 8 := by decide
      exact table ⟨Nat.card (Sylow 7 Γ),by omega⟩ t
    · have table : ∀ i : Fin 24, sl3SylowTest 264 11 i.val → i.val = 12 := by decide
      exact table ⟨Nat.card (Sylow 11 Γ),by omega⟩ t
  apply sl3PrimeAction pr cases P cp n
  have u := (normalizer (P : Set Γ)).index_mul_card
  rw [← P.card_eq_index_normalizer,n] at u
  rcases c with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rw [h] at u <;> omega

-- 264以上432未満の各候補に適用する素因数を選ぶ。
private def sl3NextPrime (n : ℕ) : ℕ :=
  match n with
  | 324 => 3
  | 280 | 300 | 315 | 340 | 380 | 400 => 5
  | 364 | 392 => 7
  | 308 | 352 | 396 => 11
  | 312 | 351 | 416 => 13
  | 272 | 408 => 17
  | 304 => 19
  | 276 | 368 => 23
  | 348 => 29
  | 372 => 31
  | 296 => 37
  | 328 => 41
  | 344 => 43
  | 376 => 47
  | 424 => 53
  | _ => if 2 ∣ n then 2 else if 3 ∣ n then 3 else if 5 ∣ n then 5 else
    if 7 ∣ n then 7 else if 11 ∣ n then 11 else if 13 ∣ n then 13 else if 17 ∣ n then 17 else if 19 ∣ n then 19 else n

-- 完全単純群の位数が432未満なら60・168・288・360のいずれかである。
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sl3Below432 {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]
    (hi : Nat.card Γ < 432) :
    Nat.card Γ = 60 ∨ Nat.card Γ = 168 ∨ Nat.card Γ = 288 ∨ Nat.card Γ = 360 := by
  by_cases h : Nat.card Γ < 264
  · exact (sl3Below264 h).imp_right Or.inl
  have table : ∀ i : Fin 168, let n := i.val + 264
      n = 264 ∨ n = 288 ∨ n = 336 ∨ n = 360 ∨ n = 420 ∨
      ((sl3NextPrime n).Prime ∧ sl3NextPrime n ∣ n ∧
        ∀ m : Fin 108, ¬ sl3SylowTest n (sl3NextPrime n) m.val) := by decide
  let i : Fin 168 := ⟨Nat.card Γ - 264,by omega⟩
  have t := table i
  dsimp only at t
  rw [show i.val + 264 = Nat.card Γ from Nat.sub_add_cancel (by omega)] at t
  rcases t with c|c|c|c|c|⟨pr,d,bad⟩
  · exact (sl3RejectPrimeAction (Γ:=Γ) 11 (by decide) (.inr rfl) (.inr ⟨rfl,c⟩)).elim
  · exact .inr (.inr (.inl c))
  · exact (sl3RejectPrimeAction (Γ:=Γ) 7 (by decide) (.inl rfl) (.inl ⟨rfl,c⟩)).elim
  · exact .inr (.inr (.inr c))
  · exact (sl3NoDiv35 (Γ:=Γ) (by rw [c]; decide) (by rw [c]; decide)).elim
  let p := sl3NextPrime (Nat.card Γ)
  have : Fact p.Prime := ⟨pr⟩
  let m := Nat.card (Sylow p Γ)
  have test : sl3SylowTest (Nat.card Γ) p m := sl3SylowFilter d (Classical.arbitrary _)
  have lo : m*2 ≤ m*p := Nat.mul_le_mul_left _ pr.two_le
  have le : 2*(m*p) ≤ Nat.card Γ := by
    obtain ⟨k,hk⟩ := test.2.2.1
    have a : m*p < Nat.card Γ := test.2.2.2.1
    have u : 2 ≤ k := by
      by_contra! l
      interval_cases k <;> simp_all
    exact (Nat.mul_le_mul_right (m*p) u).trans_eq ((Nat.mul_comm _ _).trans hk.symm)
  exact (bad ⟨m,by omega⟩ test).elim
end
