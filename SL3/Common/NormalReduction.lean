import SL3.Common.NormalWeights
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! 補題31と §3.5 の単純商への帰着。 -/
open Matrix Module Subgroup
noncomputable section

/-- 可換群では各元の固有空間は全体で不変。 -/
theorem sl3Abelian_reducible_or_scalar (K : Subgroup SL3C)
    (hc : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x) :
    sl3Reducible K ∨ K ≤ sl3Center := by
  by_cases h : K ≤ sl3Center
  · exact .inr h
  obtain ⟨x,hx,ns⟩ := Set.not_subset.mp h
  let f : Module.End ℂ Vec3C := x.val.mulVecLin
  obtain ⟨a,ha⟩ := f.exists_eigenvalue
  refine .inl ⟨f.eigenspace a,ha,?_,?_⟩
  · intro top
    apply ns
    apply Subgroup.mem_center_iff.mpr
    have he (v : Vec3C) : x.val *ᵥ v = a • v :=
      Module.End.mem_eigenspace_iff.mp (show v ∈ f.eigenspace a by rw [top]; trivial)
    intro g
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    change (g.val * x.val) *ᵥ _ = (x.val * g.val) *ᵥ _
    rw [← mulVec_mulVec,← mulVec_mulVec,he,he,mulVec_smul]
  intro g hg v hv
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  change x.val *ᵥ v = _ at hv
  change x.val *ᵥ (g.val *ᵥ v) = _
  rw [mulVec_mulVec,← SpecialLinearGroup.coe_mul,hc _ hx _ hg,SpecialLinearGroup.coe_mul,
    ← mulVec_mulVec,hv,mulVec_smul]

variable {G : Subgroup SL3C} [Finite G]

theorem sl3Lemma31 (N : Subgroup G) [N.Normal]
    (hc : ∀ x ∈ N, ∀ y ∈ N, x*y = y*x) (ns : ¬ N.map G.subtype ≤ sl3Center) :
    sl3Intransitive G ∨ sl3Imprimitive G := by
  have comm : ∀ x ∈ N.map G.subtype, ∀ y ∈ N.map G.subtype, x*y = y*x := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact congrArg Subtype.val (hc x hx y hy)
  have r := (sl3Abelian_reducible_or_scalar _ comm).resolve_right ns
  by_cases h : sl3Reducible G
  · exact .inl (sl3Theorem34 G h)
  exact .inr ⟨h,by by_contra m; exact ns (sl3ReducibleNormal_le_center N ⟨h,m⟩ r)⟩

theorem sl3ReducibleNormal_eq_center (N : Subgroup G) [N.Normal] (hp : sl3Primitive G)
    (nb : N ≠ ⊥) (hr : sl3Reducible (N.map G.subtype)) :
    N.map G.subtype = sl3Center := by
  have le := sl3ReducibleNormal_le_center N hp hr
  have d := Subgroup.card_dvd_of_le le
  rw [sl3Center_card] at d
  have c := (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ d
  have ne : N.map G.subtype ≠ ⊥ :=
    mt (Subgroup.map_eq_bot_iff_of_injective N G.subtype_injective).mp nb
  have : Finite sl3Center := (Nat.card_pos_iff.mp (by rw [sl3Center_card]; decide)).2
  exact Subgroup.eq_of_le_of_card_ge le (by
    rw [sl3Center_card,c.resolve_left (mt Subgroup.card_eq_one.mp ne)])

abbrev sl3Scalars (K : Subgroup SL3C) := sl3Center.subgroupOf K

instance sl3Scalars_normal (K : Subgroup SL3C) : (sl3Scalars K).Normal := by
  unfold sl3Scalars sl3Center
  infer_instance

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

end
