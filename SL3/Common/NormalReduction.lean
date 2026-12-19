import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import SL3.Common.NormalWeights

/-! 補題31、スカラー部分群と交換子部分群の正規化。 -/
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

-- 中心に含まれない可換正規部分群があれば、群は非推移的または非原始的である。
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

-- 有限原始群の非自明な可約正規部分群は SL(3, ℂ) の中心と一致する。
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

-- K に属するスカラー行列を K の部分群として定める。
abbrev sl3Scalars (K : Subgroup SL3C) := sl3Center.subgroupOf K

-- スカラー行列からなる部分群は正規部分群である。
instance sl3Scalars_normal (K : Subgroup SL3C) : (sl3Scalars K).Normal := by
  unfold sl3Scalars sl3Center
  infer_instance

-- K を正規化する元は K の交換子部分群も正規化する。
theorem sl3NormalizerDerived (K : Subgroup SL3C) :
    normalizer (K : Set SL3C) ≤ normalizer ((⁅K,K⁆ : Subgroup SL3C) : Set SL3C) := by
  intro g hg
  rw [mem_normalizer_iff_map_conj_eq] at hg ⊢
  rw [Subgroup.map_commutator,hg]

end
