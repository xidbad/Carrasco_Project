import SL3.Common.NormalReduction
import SL3.Section3_2.Coordinates

/-! §3.3 注意30・補題31. 3直線を置換する正規部分群から、交換子がすべて
スカラーとなる非可換正規部分群を取り出す。 -/
open Subgroup Matrix Module
noncomputable section

open scoped commutatorElement in
-- 3点の置換群の部分群の交換子部分群は τ の巡回部分群に含まれる。
theorem sl3PermDerived (D : Subgroup Perm3C) : ⁅D,D⁆ ≤ zpowers sl3Tau := by
  apply commutator_le.mpr
  intro x _ y _
  have h : ⁅x,y⁆ = 1 ∨ ⁅x,y⁆ = sl3Tau ∨ ⁅x,y⁆ = sl3Tau^2 := by
    rcases sl3SixPermutations x with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases sl3SixPermutations y with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rcases h with h|h|h <;> rw [h]
  · exact one_mem _
  · exact mem_zpowers _
  · exact pow_mem (mem_zpowers _) _

-- 基底直線系を置換する群の第3導来群は自明である。
theorem sl3DerivedDiagonal {K : Subgroup SL3C} (lines : sl3LineSystem K) :
    ⁅⁅⁅K,K⁆,⁅K,K⁆⁆,⁅⁅K,K⁆,⁅K,K⁆⁆⁆ = ⊥ := by
  obtain ⟨b,ρ,hρ⟩ := sl3LineAction K lines
  let D : Subgroup K := ⁅(⊤ : Subgroup K),⊤⁆
  have d : D.map ρ ≤ zpowers sl3Tau := by
    unfold D
    rw [Subgroup.map_commutator]
    exact sl3PermDerived _
  have e : ⁅D,D⁆ ≤ ρ.ker := by
    apply commutator_le.mpr
    intro x hx y hy
    obtain ⟨i,hi⟩ := d (show ρ x ∈ D.map ρ from ⟨_,hx,rfl⟩)
    obtain ⟨j,hj⟩ := d (show ρ y ∈ D.map ρ from ⟨_,hy,rfl⟩)
    change sl3Tau^i = ρ x at hi
    change sl3Tau^j = ρ y at hj
    rw [MonoidHom.mem_ker,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,← hi,← hj]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (by rw [← _root_.zpow_add,← _root_.zpow_add,add_comm])
  have eq : ⁅D,D⁆.map K.subtype = ⁅⁅K,K⁆,⁅K,K⁆⁆ := by
    simp only [D,Subgroup.map_commutator,Subgroup.map_top,Subgroup.range_subtype]
  rw [← eq,commutator_eq_bot_iff_le_centralizer]
  rintro _ ⟨x,hx,rfl⟩
  apply mem_centralizer_iff.mpr
  rintro _ ⟨y,hy,rfl⟩
  have fx (i : Fin 3) : ∃ a : ℂ, x.val.val *ᵥ b i = a • b i := by
    obtain ⟨a,_,u⟩ := hρ x i
    rw [MonoidHom.mem_ker.mp (e hx)] at u
    exact ⟨a,u⟩
  have fy (i : Fin 3) : ∃ a : ℂ, y.val.val *ᵥ b i = a • b i := by
    obtain ⟨a,_,u⟩ := hρ y i
    rw [MonoidHom.mem_ker.mp (e hy)] at u
    exact ⟨a,u⟩
  have m : (y.val*x.val).val.mulVecLin = (x.val*y.val).val.mulVecLin := by
    apply b.ext
    intro i
    obtain ⟨a,ha⟩ := fx i
    obtain ⟨c,hc⟩ := fy i
    change (y.val.val*x.val.val) *ᵥ b i = (x.val.val*y.val.val) *ᵥ b i
    rw [← mulVec_mulVec,← mulVec_mulVec,ha,hc,mulVec_smul,mulVec_smul,ha,hc,smul_comm]
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  exact LinearMap.congr_fun m _

-- 有限原始群の可約正規部分群はスカラー行列だけからなる。
theorem sl3NormalScalar {G K : Subgroup SL3C} [Finite G] (hp : sl3Primitive G)
    (le : K ≤ G) (n : G ≤ normalizer (K : Set SL3C)) (r : sl3Reducible K) :
    K ≤ sl3Center := by
  have : (K.subgroupOf G).Normal := normal_subgroupOf_of_le_normalizer n
  have eq := map_subgroupOf_eq_of_le le
  exact eq ▸ sl3ReducibleNormal_le_center (K.subgroupOf G) hp (eq.symm ▸ r)

-- 有限原始群の可換正規部分群はスカラー行列だけからなる。
theorem sl3AbelianScalar {G K : Subgroup SL3C} [Finite G] (hp : sl3Primitive G)
    (le : K ≤ G) (n : G ≤ normalizer (K : Set SL3C)) (ab : ⁅K,K⁆ = ⊥) :
    K ≤ sl3Center := by
  have h := commutator_eq_bot_iff_le_centralizer.mp ab
  exact (sl3Abelian_reducible_or_scalar K (fun x hx y hy =>
    mem_centralizer_iff.mp (h hy) x hx)).elim (sl3NormalScalar hp le n) id

-- 非原始な正規部分群を持つ有限原始群から、交換子部分群が非自明で中心に入る非原始正規部分群を取り出す。
theorem sl3MonomialCore {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G)
    (m : sl3HasNormal G sl3Imprimitive) :
    ∃ K : Subgroup SL3C, K ≤ G ∧ G ≤ normalizer (K : Set SL3C) ∧
      sl3Imprimitive K ∧ ⁅K,K⁆ ≤ sl3Center ∧ ⁅K,K⁆ ≠ ⊥ := by
  obtain ⟨N,hn,_,_,hi⟩ := m
  let H := N.map G.subtype
  have le : H ≤ G := map_subtype_le _
  have n : G ≤ normalizer (H : Set SL3C) := by
    apply le_normalizer_iff.mpr
    rintro g hg _ ⟨k,hk,rfl⟩
    exact ⟨_,hn.conj_mem _ hk ⟨g,hg⟩,rfl⟩
  let D := ⁅H,H⁆
  have l : D ≤ G := (commutator_le_self H).trans le
  have d : G ≤ normalizer (D : Set SL3C) := n.trans (sl3NormalizerDerived H)
  by_cases z : D ≤ sl3Center
  · refine ⟨H,le,n,hi,z,fun h => ?_⟩
    have a := sl3AbelianScalar hp le n h
    obtain ⟨u,_⟩ := hi.2
    have f (x : H) : sl3Permutes u x.val 1 := by
      obtain ⟨i,_,e⟩ := (sl3Example45 _).mp (a x.property)
      intro j
      refine ⟨sl3Omega^i,pow_ne_zero _ (Complex.exp_ne_zero _),?_⟩
      rw [← e]; ext k; simp [scalar,mulVec,diagonal_dotProduct]
    exact (sl3NoFixedLine hi.1 u (1 : H →* Perm3C) f 0).elim (fun _ h => h rfl)
  have u : ⁅D,D⁆ ≤ sl3Center := sl3AbelianScalar hp ((commutator_le_self D).trans l)
    (d.trans (sl3NormalizerDerived D)) (sl3DerivedDiagonal hi.2)
  obtain ⟨b,hb⟩ := hi.2
  exact ⟨D,l,d,⟨fun r => z (sl3NormalScalar hp l d r),b,fun g hg =>
      hb g (commutator_le_self H hg)⟩,u,fun e => z (sl3AbelianScalar hp l d e)⟩

end
