import SL3.«Section3.4».SmallSimple
import SL3.«Section3.5».CentralIndex

/-! §3.5 p.50　スカラー部分群による単純商と、その位数の候補。 -/
open Subgroup
noncomputable section

variable {G : Subgroup SL3C} [Finite G]

/-- p.50. 原始的または非原始既約な正規部分群がない場合に限って単純性を導く。 -/
theorem sl3SimpleQuotient (hp : sl3Primitive G) (m : ¬ sl3HasNormal G sl3Imprimitive)
    (p : ¬ sl3HasNormal G sl3Primitive) (r : sl3HasNormal G sl3Reducible) :
    sl3Center ≤ G ∧ IsSimpleGroup (G ⧸ sl3Scalars G) ∧
    Nat.card G = 3 * Nat.card (G ⧸ sl3Scalars G) := by
  obtain ⟨N,hn,hb,ht,hr⟩ := r
  have eq := sl3ReducibleNormal_eq_center N hp hb hr
  have le : sl3Center ≤ G := eq ▸ Subgroup.map_subtype_le N
  have he : N = sl3Scalars G := Subgroup.map_injective G.subtype_injective
    (eq.trans (map_subgroupOf_eq_of_le le).symm)
  have non : Nontrivial (G ⧸ sl3Scalars G) :=
    QuotientGroup.nontrivial_iff.mpr (he ▸ ht)
  refine ⟨le,?_,sl3CentralOrder _ le⟩
  constructor
  intro H hH
  let q := QuotientGroup.mk' (sl3Scalars G)
  let M := H.comap q
  have hm : M.Normal := hH.comap q
  have inj := Subgroup.comap_injective (QuotientGroup.mk'_surjective (sl3Scalars G))
  by_cases t : M = ⊤
  · exact .inr (inj (t.trans (Subgroup.comap_top q).symm))
  have k : (⊥ : Subgroup (G ⧸ sl3Scalars G)).comap q = sl3Scalars G :=
    QuotientGroup.ker_mk' _
  have l : sl3Scalars G ≤ M := by
    rw [← k]; exact Subgroup.comap_mono bot_le
  have b : M ≠ ⊥ := fun e => hb (eq_bot_iff.mpr (he.le.trans (l.trans e.le)))
  have red : sl3Reducible (M.map G.subtype) := by
    by_contra h
    by_cases s : sl3LineSystem (M.map G.subtype)
    · exact m ⟨M,hm,b,t,h,s⟩
    exact p ⟨M,hm,b,t,h,s⟩
  have u : M = sl3Scalars G := Subgroup.map_injective G.subtype_injective
    ((sl3ReducibleNormal_eq_center M hp b red).trans (map_subgroupOf_eq_of_le le).symm)
  exact .inl (inj (u.trans k.symm))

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
