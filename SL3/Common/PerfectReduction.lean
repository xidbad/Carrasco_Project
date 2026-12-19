import SL3.Section33.FourTriangles
import Mathlib.GroupTheory.IsPerfect

/-! §§3.4–3.6. 帰納法を経ても残る原始群には、真の既約正規部分群がない。
このとき交換子部分群が全体であり、可解な場合は既に §3.3 に含まれる。 -/
open Subgroup Matrix
open scoped commutatorElement
noncomputable section

theorem sl3Center_reducible : sl3Reducible sl3Center := by
  let W : Submodule ℂ Vec3C := LinearMap.ker (LinearMap.proj 0)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro e
    have hv : (![0,1,0] : Vec3C) ∈ W := by simp [W]
    rw [e, Submodule.mem_bot] at hv
    simpa using congrFun hv 1
  · intro e
    have hv : (![1,0,0] : Vec3C) ∈ W := e.symm ▸ Submodule.mem_top
    simp [W] at hv
  · intro g hg v hv
    obtain ⟨i,_,he⟩ := (sl3Example45 _).mp hg
    rw [← he]
    change v 0 = 0 at hv
    change (_ *ᵥ v) 0 = 0
    simp [scalar,mulVec,diagonal_dotProduct,hv]

theorem sl3Primitive_nonscalar {G : Subgroup SL3C} (hp : sl3Primitive G) : ¬ G ≤ sl3Center := by
  intro le
  obtain ⟨W,hb,ht,h⟩ := sl3Center_reducible
  exact hp.1 ⟨W,hb,ht,fun g hg => h g (le hg)⟩

theorem sl3Derived_nonscalar {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G) :
    ¬ ⁅G,G⁆ ≤ sl3Center := by
  intro h
  apply sl3Primitive_nonscalar hp
  intro x hx
  let K := zpowers x ⊔ (G ⊓ sl3Center)
  have le : K ≤ G := sup_le (zpowers_le.mpr hx) inf_le_left
  have n : G ≤ normalizer (K : Set SL3C) := by
    apply le_normalizer_iff.mpr
    intro g hg k hk
    have a := commutator_mem_commutator hg (le hk)
    have b : ⁅g,k⁆ ∈ K := (show G ⊓ sl3Center ≤ K from le_sup_right)
      ⟨commutator_le_self G a,h a⟩
    have t := K.mul_mem b hk
    rwa [commutatorElement_def,inv_mul_cancel_right] at t
  have c : K ≤ centralizer (K : Set SL3C) := by
    have r : K ≤ centralizer ({x} : Set SL3C) := by
      apply sup_le (zpowers_le.mpr (mem_centralizer_iff.mpr (by rintro _ rfl; rfl)))
      exact fun y hy => mem_centralizer_iff.mpr (fun z _ => mem_center_iff.mp hy.2 z)
    apply sup_le (zpowers_le.mpr (mem_centralizer_iff.mpr
      (fun y hy => (mem_centralizer_iff.mp (r hy) x rfl).symm)))
    exact fun y hy => mem_centralizer_iff.mpr (fun z _ => mem_center_iff.mp hy.2 z)
  exact sl3AbelianScalar hp le n (commutator_eq_bot_iff_le_centralizer.mpr c)
    (show x ∈ K from (show zpowers x ≤ K from le_sup_left) (mem_zpowers _))

theorem sl3PrimitivePerfect {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G)
    (m : ¬ sl3HasNormal G sl3Imprimitive) (n : ¬ sl3HasNormal G sl3Primitive) :
    Group.IsPerfect G := by
  let D := _root_.commutator G
  have ns : ¬ D.map G.subtype ≤ sl3Center := by
    unfold D; rw [map_subtype_commutator]; exact sl3Derived_nonscalar hp
  have b : D ≠ ⊥ := by intro e; apply ns; rw [e,Subgroup.map_bot]; exact bot_le
  have r : ¬ sl3Reducible (D.map G.subtype) := fun h =>
    ns (sl3ReducibleNormal_le_center D hp h)
  refine ⟨?_⟩
  change D = ⊤
  by_contra t
  by_cases l : sl3LineSystem (D.map G.subtype)
  · exact m ⟨D,inferInstance,b,t,r,l⟩
  exact n ⟨D,inferInstance,b,t,r,l⟩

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
