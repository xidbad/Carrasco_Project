import SL3.Section3_5.Below432
import SL3.Section3_5.Order288
import SL3.Section3_5.SimpleOrders
import SL3.Section3_7.Classification

/-! §3.7　位数から直接判定できる範囲での分類。 -/
open Subgroup
noncomputable section

-- 位数が432未満、840・504・648の約数、または1080の真の約数であること。
def sl3KnownOrder (n : ℕ) : Prop :=
  n < 432 ∨ n ∣ 840 ∨ n ∣ 504 ∨ n ∣ 648 ∨ (n ∣ 1080 ∧ n ≠ 1080)

-- 位数の条件は部分群と商に引き継がれる。
theorem sl3KnownOrder.of_dvd {m n : ℕ} (h : sl3KnownOrder n) (d : m ∣ n) (pos : 0 < n) :
    sl3KnownOrder m := by
  have l := Nat.le_of_dvd pos d
  rcases h with a|a|a|a|⟨a,b⟩
  · exact .inl (by omega)
  · exact .inr (.inl (d.trans a))
  · exact .inr (.inr (.inl (d.trans a)))
  · exact .inr (.inr (.inr (.inl (d.trans a))))
  · have := Nat.le_of_dvd (by decide : 0 < 1080) a
    exact .inr (.inr (.inr (.inr ⟨d.trans a,by omega⟩)))

-- 位数が432以上の候補を列挙する。840は位数35の議論で扱う。
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sl3KnownOrder.large {n : ℕ} (h : sl3KnownOrder n) (l : 432 ≤ n) :
    n = 504 ∨ n = 540 ∨ n = 648 ∨ n = 840 := by
  have u : n ≤ 1080 := by
    rcases h with a|a|a|a|⟨a,_⟩
    · omega
    all_goals exact (Nat.le_of_dvd (by decide) a).trans (by decide)
  have table : ∀ i : Fin 1081, 432 ≤ i.val →
      (i.val ∣ 840 ∨ i.val ∣ 504 ∨ i.val ∣ 648 ∨ (i.val ∣ 1080 ∧ i.val ≠ 1080)) →
      i.val = 504 ∨
      i.val = 540 ∨ i.val = 648 ∨ i.val = 840 := by decide
  exact table ⟨n,Nat.lt_succ_of_le u⟩ l (h.resolve_left (not_lt.mpr l))

-- 540・648はシロー部分群の個数が必要条件を満たさない。
private theorem sl3OrderReject {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    [Group.IsPerfect Γ] (p : ℕ) (hp : p.Prime) (d : p ∣ Nat.card Γ)
    (le : Nat.card Γ ≤ 648) (no : ∀ j : Fin 325, ¬ sl3SylowTest (Nat.card Γ) p j.val) :
    False := by
  have : Fact p.Prime := ⟨hp⟩
  have t := sl3SylowFilter d (Classical.arbitrary _)
  have a := (Nat.mul_le_mul_left (Nat.card (Sylow p Γ)) hp.two_le).trans_lt t.2.2.2.1
  exact no ⟨Nat.card (Sylow p Γ),by omega⟩ t

-- 上記の範囲に入る完全単純群の位数を5通りに限定する。
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sl3KnownSimpleOrder {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    [Group.IsPerfect Γ] (h : sl3KnownOrder (Nat.card Γ)) :
    Nat.card Γ = 60 ∨ Nat.card Γ = 168 ∨ Nat.card Γ = 288 ∨ Nat.card Γ = 360 ∨ Nat.card Γ = 504 := by
  by_cases l : Nat.card Γ < 432
  · rcases sl3Below432 l with e|e|e|e
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr (.inl e)))
  rcases h.large (le_of_not_gt l) with c|c|c|c
  · exact .inr (.inr (.inr (.inr c)))
  · exact (sl3OrderReject (Γ:=Γ) 5 (by decide) (by rw [c]; decide) (by rw [c]; decide)
      (by rw [c]; decide)).elim
  · exact (sl3OrderReject (Γ:=Γ) 3 (by decide) (by rw [c]; decide) (by rw [c])
      (by rw [c]; decide)).elim
  · exact (sl3NoDiv35 (Γ:=Γ) (by rw [c]) (by rw [c]; decide)).elim

-- 単純な原始群はこの範囲では H または I に共役である。
theorem sl3KnownSimple {G : Subgroup SL3C} [Finite G] [IsSimpleGroup G]
    [Group.IsPerfect G] (hp : sl3Primitive G) (h : sl3KnownOrder (Nat.card G)) : sl3HI G := by
  rcases sl3KnownSimpleOrder h with c|c|c|c|c
  · obtain ⟨P,e⟩ := sl3Simple60 G hp c
    exact ⟨P,.inl e⟩
  · obtain ⟨P,e⟩ := sl3Simple168 G hp c
    exact ⟨P,.inr e⟩
  · obtain ⟨x,hx,o⟩ := sl3SquareThree (sl3SimpleScalars hp) (by rw [c]; decide)
    exact (sl3Order288NoNine c ((orderOf_injective G.subtype G.subtype_injective ⟨x,hx⟩).symm.trans o)).elim
  · exact (sl3SimpleNot360 (sl3SimpleScalars hp) c).elim
  · exact (sl3SimpleNot504 c).elim

-- 中心を含む完全群では、単純商の位数が9の倍数となり、群の位数は864以上になる。
theorem sl3KnownCentral {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]
    [IsSimpleGroup (G ⧸ sl3Scalars G)] (z : sl3Center ≤ G)
    (h : sl3KnownOrder (Nat.card G)) : False := by
  have c := sl3CentralOrder G z
  have n := sl3PerfectCenterOrder z
  have k := h.of_dvd (show Nat.card (G ⧸ sl3Scalars G) ∣ Nat.card G by
    rw [c]; exact dvd_mul_left _ _) Nat.card_pos
  have u : Nat.card G < 864 := by
    by_contra! l
    rcases h.large (by omega) with e|e|e|e <;> omega
  rcases sl3KnownSimpleOrder k with e|e|e|e|e
  · rw [e] at n; contradiction
  · rw [e] at n; contradiction
  · rw [e] at c; omega
  · rw [e] at c; omega
  · rw [e] at c; omega

-- この位数範囲では、原始群の分類に外部の位数制限や L の同定は不要である。
theorem sl3PrimitiveOfKnownOrder (G : Subgroup SL3C) [Finite G]
    (h : sl3KnownOrder (Nat.card G)) (hp : sl3Primitive G) : sl3Exceptional G := by
  apply sl3PrimitiveLocal G hp
  · intro H le fin prim simple perf
    exact sl3KnownSimple prim (h.of_dvd (card_dvd_of_le le) Nat.card_pos)
  · intro H le fin prim z simple perf
    exact (sl3KnownCentral z (h.of_dvd (card_dvd_of_le le) Nat.card_pos)).elim

-- 位数が432未満、840・504・648の約数、または1080の真の約数なら共役を除いて分類できる。
theorem sl3Classification_of_knownOrder (G : Subgroup SL3C) [Finite G]
    (h : sl3KnownOrder (Nat.card G)) : sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G := by
  by_cases hp : sl3Primitive G
  · exact .inr (.inr (sl3PrimitiveOfKnownOrder G h hp))
  exact (sl3Section37_nonprimitive G hp).imp_right Or.inl

-- 位数432未満の有限部分群に対する分類。
theorem sl3Classification_lt432 (G : Subgroup SL3C) [Finite G]
    (h : Nat.card G < 432) : sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G :=
  sl3Classification_of_knownOrder G (.inl h)

end
