import SL3.Section3_4.SylowFilter

/-! 小位数の完全単純群を、位数の上限だけから絞る。 -/
noncomputable section

-- 各候補 n を除外するために調べる素数。通常は最小素因数で十分である。
private def sl3TestPrime (n : ℕ) : ℕ :=
  match n with
  | 72 | 108 | 144 | 216 => 3
  | 120 | 140 | 180 | 200 | 240 => 5
  | 56 | 84 | 252 => 7
  | 88 | 132 | 176 | 220 => 11
  | 104 | 156 | 208 | 260 => 13
  | 136 | 204 => 17
  | 152 | 228 => 19
  | 184 => 23
  | 232 => 29
  | 248 => 31
  | _ => if 2 ∣ n then 2 else if 3 ∣ n then 3 else if 5 ∣ n then 5 else
    if 7 ∣ n then 7 else if 11 ∣ n then 11 else if 13 ∣ n then 13 else n

-- 264 未満の有限完全単純群の位数は 60 または 168。
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem sl3Below264 {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]
    (hi : Nat.card Γ < 264) : Nat.card Γ = 60 ∨ Nat.card Γ = 168 := by
  have table : ∀ n : Fin 264, 1 < n.val → n.val = 60 ∨ n.val = 168 ∨
      ((sl3TestPrime n.val).Prime ∧ sl3TestPrime n.val ∣ n.val ∧
        ∀ m : Fin 66, ¬ sl3SylowTest n.val (sl3TestPrime n.val) m.val) := by decide
  have pos : 1 < Nat.card Γ := by
    let := Fintype.ofFinite Γ
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  rcases table ⟨Nat.card Γ,hi⟩ pos with h|h|⟨pr,d,bad⟩
  · exact .inl h
  · exact .inr h
  let p := sl3TestPrime (Nat.card Γ)
  have : Fact p.Prime := ⟨pr⟩
  let m := Nat.card (Sylow p Γ)
  have t : sl3SylowTest (Nat.card Γ) p m := sl3SylowFilter d (Classical.arbitrary _)
  have lo : m*2 ≤ m*p := Nat.mul_le_mul_left _ pr.two_le
  have le : 2*(m*p) ≤ Nat.card Γ := by
    obtain ⟨k,hk⟩ := t.2.2.1
    have a : m*p < Nat.card Γ := t.2.2.2.1
    have u : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp_all
    exact (Nat.mul_le_mul_right (m*p) u).trans_eq ((Nat.mul_comm _ _).trans hk.symm)
  exact (bad ⟨m,by omega⟩ t).elim

end
