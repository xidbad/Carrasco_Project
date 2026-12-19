import SL3.Common.PerfectReduction
import SL3.Section3_3.FourTriangles

/-! §3.6 p.52. (E), (F), (G) の正規化群はすべて C′ を正規化する。 -/
open Subgroup Matrix Module
noncomputable section

/-- 共役後の座標で正規化される部分群を元の座標へ戻す。 -/
theorem sl3PullNormal {G : Subgroup SL3C} (N : Subgroup G) [N.Normal]
    {P : SL3C} {D : Subgroup SL3C} (le : D ≤ sl3Conjugate (N.map G.subtype) P)
    (step : normalizer (sl3Conjugate (N.map G.subtype) P : Set SL3C) ≤
      normalizer (D : Set SL3C)) :
    sl3Conjugate D P⁻¹ ≤ G ∧ G ≤ normalizer (sl3Conjugate D P⁻¹ : Set SL3C) := by
  have nor : G ≤ normalizer (N.map G.subtype : Set SL3C) := by
    apply le_normalizer_iff.mpr
    rintro g hg _ ⟨k,hk,rfl⟩
    exact ⟨_,(inferInstance : N.Normal).conj_mem _ hk ⟨g,hg⟩,rfl⟩
  have tr (K : Subgroup SL3C) (Q : SL3C) :
      sl3Conjugate (normalizer (K : Set SL3C)) Q =
      normalizer (sl3Conjugate K Q : Set SL3C) :=
    Subgroup.map_normalizer_eq_of_bijective K (MulAut.conj Q).bijective
  have a : sl3Conjugate D P⁻¹ ≤ sl3Conjugate (sl3Conjugate (N.map G.subtype) P) P⁻¹ :=
    Subgroup.map_mono le
  rw [sl3Conjugate_cancel] at a
  refine ⟨a.trans (Subgroup.map_subtype_le N),?_⟩
  have m : sl3Conjugate G P ≤ sl3Conjugate (normalizer (N.map G.subtype : Set SL3C)) P :=
    Subgroup.map_mono nor
  rw [tr] at m
  have z : sl3Conjugate (sl3Conjugate G P) P⁻¹ ≤ sl3Conjugate (normalizer (D : Set SL3C)) P⁻¹ :=
    Subgroup.map_mono (m.trans step)
  rwa [sl3Conjugate_cancel,tr] at z

-- 有限原始群の正規部分群が共役で E とヘッセ群 G の間に移るなら、非原始な真の非自明正規部分群が存在する。
theorem sl3NormalHessian {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G)
    (N : Subgroup G) [N.Normal] {P : SL3C}
    (lo : sl3E ≤ sl3Conjugate (N.map G.subtype) P)
    (hi : sl3Conjugate (N.map G.subtype) P ≤ sl3G) :
    sl3HasNormal G sl3Imprimitive := by
  obtain ⟨le,nor⟩ := sl3PullNormal N
    (sl3HessianChain.1.trans (sl3HessianChain.2.1.trans lo)) (sl3NormalizeC lo hi)
  let D := sl3Conjugate sl3C' P⁻¹
  let M := D.subgroupOf G
  have : M.Normal := normal_subgroupOf_of_le_normalizer nor
  have eq : M.map G.subtype = D := map_subgroupOf_eq_of_le le
  have card : Nat.card D = 27 :=
    (Subgroup.card_map_of_injective (MulAut.conj P⁻¹).injective).trans sl3C_card
  have lines : sl3LineSystem (M.map G.subtype) := eq.symm ▸ sl3Conjugate_lines sl3CLines _
  refine ⟨M,inferInstance,?_,?_,?_,lines⟩
  · intro e
    rw [← eq,e,Subgroup.map_bot,Subgroup.card_bot] at card
    contradiction
  · intro e
    rw [e,Subgroup.map_top,Subgroup.range_subtype] at lines
    exact hp.2 lines
  · intro r
    have d := card_dvd_of_le (sl3ReducibleNormal_le_center M hp r)
    rw [eq,card,sl3Center_card] at d
    exact (by decide : ¬ 27 ∣ 3) d

-- 有限可解原始群は非原始な真の非自明正規部分群を持つ。
theorem sl3PrimitiveSolvable {G : Subgroup SL3C} [Finite G] [Group.IsSolvable G]
    (hp : sl3Primitive G) : sl3HasNormal G sl3Imprimitive := by
  by_contra m
  by_cases n : sl3HasNormal G sl3Primitive
  · obtain ⟨N,hn,_,ht,p⟩ := n
    let K := N.map G.subtype
    have : Finite K := Set.finite_coe_iff.mpr ((Set.toFinite (N : Set G)).image G.subtype)
    have : Group.IsSolvable K := Group.isSolvable_of_isSolvable_injective
      (Subgroup.inclusion_injective (map_subtype_le N))
    obtain ⟨P,e⟩ := sl3Section33 p (sl3PrimitiveSolvable p)
    apply m
    apply sl3NormalHessian hp N (P := P)
    · rcases e with e|e|e <;> rw [e]
      · exact sl3HessianChain.2.2.1
      · exact sl3EG
    · rcases e with e|e|e <;> rw [e]
      · exact sl3EG
      · exact sl3HessianChain.2.2.2
  have := sl3PrimitivePerfect hp m n
  have : Nontrivial G := by
    obtain ⟨x,hx,b⟩ := Set.not_subset.mp (sl3Primitive_nonscalar hp)
    exact ⟨⟨x,hx⟩,1,fun e => b (by rw [show x = 1 from congrArg Subtype.val e]; exact one_mem _)⟩
  exact Group.IsPerfect.not_isSolvable G inferInstance
termination_by Nat.card G
decreasing_by
  rw [Subgroup.card_map_of_injective G.subtype_injective]
  have hlt := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr ht)
  rwa [Subgroup.card_top] at hlt

end
