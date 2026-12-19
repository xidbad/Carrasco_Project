import SL3.Section34.SimpleRestrictions
import SL3.Section35.CentralIndex

/-! p.48. 位数が120または168の約数となる非可換単純群の位数を絞る。
原文で引用されている小位数単純群の表に代え、Sylow の定理と剰余類作用で検証する。 -/
open Subgroup
noncomputable section

theorem sl3CosetInjective {Γ : Type} [Group Γ] [IsSimpleGroup Γ] (H : Subgroup Γ)
    (ne : H ≠ ⊤) : Function.Injective (MulAction.toPermHom Γ (Γ ⧸ H)) := by
  rw [← MonoidHom.ker_eq_bot_iff,← H.normalCore_eq_ker]
  exact (Subgroup.Normal.eq_bot_or_eq_top H.normalCore).resolve_right
    (fun e => ne (top_unique (e ▸ H.normalCore_le)))

theorem sl3IndexBound {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] (H : Subgroup Γ)
    (ne : H ≠ ⊤) : Nat.card Γ ≤ H.index.factorial := by
  rw [index_eq_card,← Nat.card_perm]
  exact Nat.card_le_card_of_injective _ (sl3CosetInjective H ne)

theorem sl3NotIndexSix {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]
    (H : Subgroup Γ) (six : H.index = 6) (card : Nat.card Γ = 90 ∨ Nat.card Γ = 120 ∨ Nat.card Γ = 180) : False := by
  classical
  let X := Γ ⧸ H
  let := Fintype.ofFinite X
  have c : Nat.card X = 6 := six
  have fc : Fintype.card X = 6 := by rw [← Nat.card_eq_fintype_card,c]
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by rw [fc]; decide)
  let f := MulAction.toPermHom Γ X
  have inj := sl3CosetInjective H (fun e => by rw [e,Subgroup.index_top] at six; contradiction)
  have sub : ∀ a : Γ, f a ∈ alternatingGroup X := fun a =>
    Equiv.Perm.mem_alternatingGroup.mpr (Group.Abelianization.commutator_le_ker
      (Equiv.Perm.sign.comp f) Group.IsPerfect.mem_commutator)
  let g := f.codRestrict (alternatingGroup X) sub
  have gi : Function.Injective g := fun _ _ h => inj (congrArg Subtype.val h)
  have r : Nat.card g.range = Nat.card Γ := by
    rw [← Subgroup.map_top,Subgroup.card_map_of_injective gi,Subgroup.card_top]
  have a : Nat.card (alternatingGroup X) = 360 := by rw [nat_card_alternatingGroup,c]; decide
  have : IsSimpleGroup (alternatingGroup X) := alternatingGroup.isSimpleGroup (by rw [c]; decide)
  have i := g.range.index_mul_card
  rw [r,a] at i
  have h : 1 < g.range.index ∧ g.range.index ≤ 4 := by
    rcases card with e|e|e <;> rw [e] at i <;> omega
  have bad := sl3IndexBound g.range (by intro e; rw [e,Subgroup.index_top] at h; omega)
  rw [a] at bad
  exact (by decide : ¬ 360 ≤ Nat.factorial 4) (bad.trans (Nat.factorial_le h.2))

theorem sl3SylowCount {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]
    {p : ℕ} [Fact p.Prime] (d : p ∣ Nat.card Γ) :
    ∃ m : ℕ, m ∣ Nat.card Γ ∧ m ≡ 1 [MOD p] ∧ 1 < m ∧ m*p < Nat.card Γ ∧
      (3 < m ∨ Nat.card Γ ≤ 6) ∧ (4 < m ∨ Nat.card Γ ≤ 24) ∧
      (m ≠ 6 ∨ ¬ (Nat.card Γ = 90 ∨ Nat.card Γ = 120 ∨ Nat.card Γ = 180)) := by
  let P : Sylow p Γ := Classical.arbitrary _
  let N := normalizer (P : Set Γ)
  have nt : N ≠ ⊤ := by
    intro e
    have : (P : Subgroup Γ).Normal := normalizer_eq_top_iff.mp e
    have t := (Subgroup.Normal.eq_bot_or_eq_top (P : Subgroup Γ)).resolve_left (P.ne_bot_of_dvd_card d)
    have u := P.isPGroup
    rw [t] at u
    have := u.isNilpotent
    exact Group.IsPerfect.not_isSolvable Γ (Group.isSolvable_of_surjective
      (MonoidHom.range_eq_top.mp (Subgroup.range_subtype ⊤)))
  have le : (P : Subgroup Γ) ≤ N := le_normalizer
  have low := Nat.le_of_dvd Nat.card_pos (P.dvd_card_of_dvd_card d)
  have bound : p < Nat.card N := by
    by_contra! h
    have eq := Subgroup.eq_of_le_of_card_ge le (h.trans low)
    have c : Nat.card (P : Subgroup Γ) = p := by rw [← eq] at h; omega
    have := isCyclic_of_prime_card c
    have cent : N ≤ centralizer (P : Set Γ) := by
      rw [← eq]
      intro x hx
      exact mem_centralizer_iff.mpr (fun y hy => congrArg Subtype.val
        (mul_comm' (⟨y,hy⟩ : P) ⟨x,hx⟩))
    have ne := MonoidHom.not_dvd_card_ker_transferSylow P cent
    have k : (MonoidHom.transferSylow P cent).ker = ⊤ := top_unique
      (fun _ _ => Group.Abelianization.commutator_le_ker _ Group.IsPerfect.mem_commutator)
    rw [k,Subgroup.card_top] at ne
    exact ne d
  refine ⟨N.index,N.index_dvd_card,?_,N.one_lt_index_of_ne_top nt,?_,?_,?_,?_⟩
  · rw [← Sylow.card_eq_index_normalizer P]
    exact card_sylow_modEq_one _ _
  · exact (Nat.mul_lt_mul_of_pos_left bound N.index_pos).trans_eq N.index_mul_card
  · exact or_iff_not_imp_left.mpr (fun h =>
      (sl3IndexBound N nt).trans ((Nat.factorial_le (le_of_not_gt h)).trans (by decide)))
  · exact or_iff_not_imp_left.mpr (fun h =>
      (sl3IndexBound N nt).trans ((Nat.factorial_le (le_of_not_gt h)).trans (by decide)))
  · exact or_iff_not_imp_left.mpr (fun e => sl3NotIndexSix N (not_ne_iff.mp e))

def sl3CountTest (n p m : ℕ) : Prop :=
  m ∣ n ∧ m % p = 1 % p ∧ 1 < m ∧ m*p < n ∧ (3 < m ∨ n ≤ 6) ∧ (4 < m ∨ n ≤ 24) ∧
    (m ≠ 6 ∨ ¬ (n = 90 ∨ n = 120 ∨ n = 180))

instance (n p m : ℕ) : Decidable (sl3CountTest n p m) := by
  unfold sl3CountTest; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem sl3SmallSimpleOrder (Γ : Type) [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    [Group.IsPerfect Γ] (d : Nat.card Γ ∣ 120 ∨ Nat.card Γ ∣ 168) :
    Nat.card Γ = 60 ∨ Nat.card Γ = 168 := by
  let n := Nat.card Γ
  have check (p : ℕ) (hp : p.Prime) (dv : p ∣ n) : ∃ m : Fin 169, sl3CountTest n p m := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨m,dm,hm⟩ := sl3SylowCount (Γ := Γ) dv
    have hi : n ≤ 168 := d.elim (fun a => (Nat.le_of_dvd (by decide) a).trans (by decide))
      (Nat.le_of_dvd (by decide))
    have le : m ≤ n := Nat.le_of_dvd Nat.card_pos dm
    exact ⟨⟨m,by omega⟩,dm,hm⟩
  have pos : 1 < n := by
    let := Fintype.ofFinite Γ
    unfold n
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hi : n ≤ 168 := d.elim (fun a => (Nat.le_of_dvd (by decide) a).trans (by decide))
    (Nat.le_of_dvd (by decide))
  let i : Fin 169 := ⟨n,by omega⟩
  have table : ∀ j : Fin 169, 1 < j.val → (j.val ∣ 120 ∨ j.val ∣ 168) →
      j.val = 60 ∨ j.val = 168 ∨
      ∃ p : Fin 8, Nat.Prime p.val ∧ p.val ∣ j.val ∧
        ¬ ∃ m : Fin 169, sl3CountTest j.val p.val m.val := by decide
  rcases table i pos d with e|e|⟨p,hp,dv,bad⟩
  · exact .inl e
  · exact .inr e
  · exact (bad (check p hp dv)).elim

theorem sl3Page48 (G : Subgroup SL3C) [Finite G] [IsSimpleGroup G] [Group.IsPerfect G]
    (z : sl3Scalars G = ⊥) (b : SL3SimpleBounds G) :
    Nat.card G = 60 ∨ Nat.card G = 168 :=
  sl3SmallSimpleOrder G (sl3SimpleDivisors G z b)

/- p.50. 完全群の場合、中心による商の位数が9の倍数となる。
原典の三つの上限から360と504だけが残る。 -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem sl3SmallCentralOrder (Γ : Type) [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    [Group.IsPerfect Γ] (nine : 9 ∣ Nat.card Γ)
    (d : Nat.card Γ ∣ 216 ∨ Nat.card Γ ∣ 360 ∨ Nat.card Γ ∣ 504) :
    Nat.card Γ = 360 ∨ Nat.card Γ = 504 := by
  obtain ⟨k,hk⟩ := nine
  have hi : Nat.card Γ ≤ 504 := by
    rcases d with h|h|h <;> exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  have check (p : ℕ) (hp : p.Prime) (dv : p ∣ 9*k) :
      ∃ m : Fin 505, sl3CountTest (9*k) p m := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← hk] at dv ⊢
    obtain ⟨m,dm,hm⟩ := sl3SylowCount (Γ := Γ) dv
    have le : m ≤ Nat.card Γ := Nat.le_of_dvd Nat.card_pos dm
    exact ⟨⟨m,by omega⟩,dm,hm⟩
  have pos : 0 < Nat.card Γ := Nat.card_pos
  let i : Fin 57 := ⟨k,by omega⟩
  have table : ∀ j : Fin 57, 0 < j.val →
      (9*j.val ∣ 216 ∨ 9*j.val ∣ 360 ∨ 9*j.val ∣ 504) →
      9*j.val = 360 ∨ 9*j.val = 504 ∨
      ∃ p : Fin 8, Nat.Prime p.val ∧ p.val ∣ 9*j.val ∧
        ¬ ∃ m : Fin 505, sl3CountTest (9*j.val) p.val m.val := by decide
  rw [hk] at d ⊢
  rcases table i (show 0 < k by omega) d with e|e|⟨p,hp,dv,bad⟩
  · exact .inl e
  · exact .inr e
  · exact (bad (check p hp dv)).elim

end
