import SL3.Section3_4.SmallSimple
import SL3.Section3_4.Permutations

/-! §3.4.1 p.48　位数60の完全単純群を交代群 A₅ と同定する。 -/
open Subgroup Equiv
noncomputable section

variable {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]

-- Sylow 5 部分群の個数は6。共役作用を6点上の偶置換で表す。
theorem sl3Order60Action (c : Nat.card Γ = 60) :
    ∃ f : Γ →* alternatingGroup (Fin 6), Function.Injective f := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : Sylow 5 Γ := Classical.arbitrary _
  let N := normalizer (P : Set Γ)
  have cp : Nat.card (P : Subgroup Γ) = 5 := by
    have hp {k : ℕ} := (by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (k:=k) (by decide : 60 ≠ 0)
    have lo : 1 ≤ (60 : ℕ).factorization 5 := hp.mp (by decide)
    have hi : ¬ 2 ≤ (60 : ℕ).factorization 5 := mt hp.mpr (by decide)
    rw [Sylow.card_eq_multiplicity,c,show (60 : ℕ).factorization 5 = 1 by omega,pow_one]
  have nt : N ≠ ⊤ := by
    intro h
    have : (P : Subgroup Γ).Normal := normalizer_eq_top_iff.mp h
    rcases Subgroup.Normal.eq_bot_or_eq_top (P : Subgroup Γ) with e|e
    · rw [e,card_bot] at cp; contradiction
    · rw [e,card_top,c] at cp; contradiction
  have d : N.index ∣ 12 := by
    have u : 5 ∣ Nat.card N := cp ▸ Subgroup.card_dvd_of_le
      (show (P : Subgroup Γ) ≤ N from le_normalizer)
    apply Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 5)
    exact (Nat.mul_dvd_mul_left _ u).trans (dvd_of_eq (N.index_mul_card.trans c))
  have r : N.index % 5 = 1 := by
    have e := card_sylow_modEq_one 5 Γ
    rw [Sylow.card_eq_index_normalizer P] at e
    exact e
  have n : N.index = 6 := by
    have := Nat.le_of_dvd (by decide : 0 < 12) d
    have := N.one_lt_index_of_ne_top nt
    rcases (show N.index = 6 ∨ N.index = 11 by omega) with h|h
    · exact h
    · rw [h] at d; contradiction
  let X := Γ ⧸ N
  let := Fintype.ofFinite X
  let e : X ≃ Fin 6 := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact n)
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Γ X)
  have alt (g : Γ) : f g ∈ alternatingGroup (Fin 6) := Equiv.Perm.mem_alternatingGroup.mpr
    (Group.Abelianization.commutator_le_ker (Equiv.Perm.sign.comp f) Group.IsPerfect.mem_commutator)
  exact ⟨f.codRestrict _ alt,fun _ _ h => sl3CosetInjective N nt
    (e.permCongrHom.injective (congrArg Subtype.val h))⟩

-- A₆ での指数も6。剰余類への作用を単位剰余類以外の5点に制限する。
theorem sl3Order60A5 (c : Nat.card Γ = 60) :
    Nonempty (Γ ≃* alternatingGroup (Fin 5)) := by
  classical
  obtain ⟨f,inj⟩ := sl3Order60Action c
  let A := alternatingGroup (Fin 6)
  have : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  have ci : f.range.index = 6 := by
    have i := f.range.index_mul_card
    rw [← Subgroup.map_top,Subgroup.card_map_of_injective inj,Subgroup.card_top,c,
      nat_card_alternatingGroup,Nat.card_fin,Subgroup.map_top] at i
    norm_num [Nat.factorial] at i
    omega
  let X := A ⧸ f.range
  let := Fintype.ofFinite X
  let p : X := QuotientGroup.mk (1 : A)
  let t := MulAction.toPermHom A X
  have ti : Function.Injective t :=
    sl3CosetInjective _ (by intro h; rw [h,index_top] at ci; contradiction)
  have fix (g : Γ) : t (f g) p = p := by
    change QuotientGroup.mk (f g * 1) = (QuotientGroup.mk 1 : X)
    rw [mul_one,QuotientGroup.eq]
    simp
  let Y := {a : X // a ≠ p}
  let := Fintype.ofFinite Y
  have ny : Fintype.card Y = 5 := by
    have nx : Fintype.card X = 6 := by rw [← Nat.card_eq_fintype_card]; exact ci
    have eq : Fintype.card {a : X // a = p} = 1 := by simp
    exact (Fintype.card_subtype_compl (fun a => a = p)).trans (by rw [nx,eq])
  let e : Y ≃ Fin 5 := Fintype.equivFinOfCardEq ny
  have keep (g : Γ) (x : X) : t (f g) x ≠ p ↔ x ≠ p := by
    exact not_congr (by rw [← fix g, (t (f g)).injective.eq_iff,fix])
  let u : Γ →* Perm Y := {
    toFun := fun g => (t (f g)).subtypePerm (keep g)
    map_one' := by ext x; simp
    map_mul' := by intro a b; ext x; simp }
  have ui : Function.Injective u := by
    intro a b h
    apply inj
    apply ti
    apply Equiv.ext
    intro x
    by_cases hx : x = p
    · rw [hx,fix,fix]
    exact congrArg Subtype.val (DFunLike.congr_fun h (⟨x,hx⟩ : Y))
  let v := e.permCongrHom.toMonoidHom.comp u
  have alt (g : Γ) : v g ∈ alternatingGroup (Fin 5) := Equiv.Perm.mem_alternatingGroup.mpr
    (Group.Abelianization.commutator_le_ker (Equiv.Perm.sign.comp v) Group.IsPerfect.mem_commutator)
  let w := v.codRestrict _ alt
  let := Fintype.ofFinite Γ
  refine ⟨MulEquiv.ofBijective w ((Fintype.bijective_iff_injective_and_card w).mpr ⟨?_,?_⟩)⟩
  · exact fun _ _ h => ui (e.permCongrHom.injective (congrArg Subtype.val h))
  · rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,c,nat_card_alternatingGroup,
      Nat.card_fin]; decide

theorem sl3Order60H (c : Nat.card Γ = 60) : Nonempty (Γ ≃* sl3H) := by
  obtain ⟨e⟩ := sl3Order60A5 c
  exact ⟨e.trans sl3HEquivA5.symm⟩

end
