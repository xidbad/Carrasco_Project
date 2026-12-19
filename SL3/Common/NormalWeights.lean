import SL3.Common.Center
import SL3.Section3_1.Reducible

/-! §§3.3, 3.5. 正規部分群の共通固有空間とスカラー部分群。 -/
open Matrix Module Subgroup
noncomputable section

-- 可約性から共通固有ベクトルを取り出す。
theorem sl3Eigenvector_of_reducible (K : Subgroup SL3C) [Finite K] (h : sl3Reducible K) :
    ∃ v : Vec3C, v ≠ 0 ∧ ∀ n ∈ K, ∃ a : ℂ, n.val *ᵥ v = a • v := by
  have line (W : Submodule ℂ Vec3C) (stable : sl3Stable K W) (dim : finrank ℂ W = 1) :
      ∃ v : Vec3C, v ≠ 0 ∧ ∀ n ∈ K, ∃ a : ℂ, n.val *ᵥ v = a • v := by
    obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show W ≠ ⊥ by intro e; rw [Submodule.finrank_eq_zero.mpr e] at dim; contradiction)
    refine ⟨v,ne,fun n hn => ?_⟩
    let u : W := ⟨v,hv⟩
    have un : u ≠ 0 := fun e => ne (congrArg Subtype.val e)
    have mem : (⟨_,stable n hn v hv⟩ : W) ∈ Submodule.span ℂ {u} := by
      rw [(finrank_eq_one_iff_of_ne_zero u un).mp dim]; trivial
    obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp mem
    exact ⟨a,congrArg Subtype.val e.symm⟩
  obtain ⟨W,hb,ht,hw⟩ := h
  obtain ⟨U,hc,hu⟩ := sl3InvariantComplement K W hw
  have a : finrank ℂ W ≠ 0 := mt Submodule.finrank_eq_zero.mp hb
  have b : finrank ℂ U ≠ 0 := by
    intro e
    have u := hc.sup_eq_top
    rw [Submodule.finrank_eq_zero.mp e,sup_bot_eq] at u
    exact ht u
  have dim := Submodule.finrank_add_eq_of_isCompl hc
  rw [show finrank ℂ Vec3C = 3 by simp [Vec3C]] at dim
  by_cases m : finrank ℂ W = 1
  · exact line W hw m
  exact line U hu (by omega)

variable {G : Subgroup SL3C} (N : Subgroup G)

-- 各元 n の固有値が a(n) となる共通固有空間を定める。
def sl3Weight (a : N → ℂ) : Submodule ℂ Vec3C where
  carrier := {v | ∀ n : N, n.val.val.val *ᵥ v = a n • v}
  zero_mem' := by intro n; simp
  add_mem' := by
    intro x y hx hy n
    rw [mulVec_add,hx n,hy n,smul_add]
  smul_mem' := by
    intro c x hx n
    rw [mulVec_smul,hx n,smul_comm]

variable [N.Normal]

-- 正規部分群の元を g⁻¹ で共役して重み a を移す。
def sl3ShiftWeight (g : G) (a : N → ℂ) (n : N) :=
  a ⟨g⁻¹ * n.val * g, by simpa using (inferInstance : N.Normal).conj_mem _ n.property g⁻¹⟩

-- 重み a のベクトルに g を作用させると移した重みの空間に入る。
theorem sl3ShiftWeight_mem (g : G) (a : N → ℂ) {v : Vec3C} (hv : v ∈ sl3Weight N a) :
    g.val.val *ᵥ v ∈ sl3Weight N (sl3ShiftWeight N g a) := by
  intro n
  let m : N := ⟨g⁻¹*n.val*g,by simpa using (inferInstance : N.Normal).conj_mem _ n.property g⁻¹⟩
  have eq : n.val.val.val * g.val.val = g.val.val * m.val.val.val := by
    change (n.val*g).val.val = (g*m.val).val.val
    simp [m,mul_assoc]
  rw [mulVec_mulVec,eq,← mulVec_mulVec,hv m,mulVec_smul]
  rfl

-- 非零の共通固有ベクトルに対応する重みは一意である。
omit [N.Normal] in
theorem sl3Weight_unique {a b : N → ℂ} {v : Vec3C} (ne : v ≠ 0)
    (ha : v ∈ sl3Weight N a) (hb : v ∈ sl3Weight N b) : a = b := by
  funext n
  exact smul_left_injective ℂ ne ((ha n).symm.trans (hb n))

/-- 3次元では2次元以上の共通固有空間は任意の共役と非零に交わる。 -/
theorem sl3LargeWeight (irr : ¬ sl3Reducible G) (a : N → ℂ)
    (dim : 2 ≤ finrank ℂ (sl3Weight N a)) : sl3Weight N a = ⊤ := by
  let W := sl3Weight N a
  by_contra nt
  have nb : W ≠ ⊥ := by
    intro e
    have z := Submodule.finrank_eq_zero.mpr e
    change finrank ℂ (sl3Weight N a) = 0 at z
    omega
  apply irr
  refine ⟨W,nb,nt,fun g hg v hv => ?_⟩
  let f := (SpecialLinearGroup.toLin' g).toLinearMap
  let U := W.map f
  have d : finrank ℂ W = finrank ℂ U :=
    (Submodule.equivMapOfInjective f (SpecialLinearGroup.toLin' g).injective W).finrank_eq
  have e := Submodule.finrank_sup_add_finrank_inf_eq W U
  have l := (W ⊔ U).finrank_le
  rw [show finrank ℂ Vec3C = 3 by simp [Vec3C]] at l
  change 2 ≤ finrank ℂ W at dim
  have ene : W ⊓ U ≠ ⊥ := by
    intro eq
    have z := Submodule.finrank_eq_zero.mpr eq
    rw [z,add_zero,← d] at e
    linarith
  obtain ⟨x,⟨hw,y,hy,rfl⟩,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ene
  have b := sl3Weight_unique N nx hw (sl3ShiftWeight_mem N ⟨g,hg⟩ a hy)
  have m := sl3ShiftWeight_mem N ⟨g,hg⟩ a hv
  rw [← b] at m
  exact m


-- 既約性のもとで一つの非零の重みベクトルから共通固有ベクトルの基底を得る。
theorem sl3WeightBasis [Finite G] (irr : ¬ sl3Reducible G) (a : N → ℂ)
    (v : Vec3C) (ne : v ≠ 0) (hv : v ∈ sl3Weight N a) :
    ∃ (b : SL3Basis) (χ : Fin 3 → N → ℂ), ∀ i, b i ∈ sl3Weight N (χ i) := by
  let orb : G → Vec3C := fun g => g.val.val *ᵥ v
  have span : Submodule.span ℂ (Set.range orb) = ⊤ := by
    by_contra ht
    apply irr
    refine ⟨_,?_,ht,fun g hg x hx => ?_⟩
    · intro e
      have m := Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := orb) 1)
      rw [e] at m
      change orb 1 = 0 at m
      exact ne (by simpa [orb] using m)
    · induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u,rfl⟩ := hy
        apply Submodule.subset_span
        exact ⟨(⟨g,hg⟩ : G)*u,by simp [orb,mulVec_mulVec]⟩
      | zero => simp
      | add x y _ _ h k => rw [mulVec_add]; exact Submodule.add_mem _ h k
      | smul c x _ h => rw [mulVec_smul]; exact Submodule.smul_mem _ c h
  obtain ⟨s,hs,he,li⟩ := exists_linearIndependent ℂ (Set.range orb)
  let := ((Set.finite_range orb).subset hs).fintype
  have sp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : s → Vec3C)) := by
    rw [Subtype.range_coe,he,span]
  let B := Basis.mk li sp
  have card : Fintype.card s = 3 := by
    rw [← finrank_eq_card_basis B]; simp [Vec3C]
  let f := Fintype.equivFinOfCardEq card
  have h (i : Fin 3) : ∃ u : G, orb u = B.reindex f i := by
    rw [Basis.reindex_apply,Basis.mk_apply]
    exact hs (f.symm i).property
  choose u hu using h
  refine ⟨B.reindex f,fun i => sl3ShiftWeight N (u i) a,?_⟩
  exact fun i => (hu i) ▸ sl3ShiftWeight_mem N (u i) a hv

-- 共通固有基底で非零の座標を持つ重みベクトルの重みは基底に現れる。
omit [N.Normal] in
theorem sl3Weight_of_coord (b : SL3Basis) (χ : Fin 3 → N → ℂ)
    (hb : ∀ i, b i ∈ sl3Weight N (χ i)) {v : Vec3C} {a : N → ℂ}
    (hv : v ∈ sl3Weight N a) (ne : v ≠ 0) :
    ∃ i, a = χ i := by
  have coord : ∃ i, b.equivFun v i ≠ 0 := by
    by_contra! h
    exact ne (b.equivFun.injective (by rw [map_zero]; exact funext h))
  obtain ⟨i,hi⟩ := coord
  refine ⟨i,?_⟩
  funext n
  apply mul_right_cancel₀ hi
  have u := congrFun (congrArg b.equivFun (hv n)) i
  have rep := congrArg (fun w => n.val.val.val *ᵥ w) (b.sum_equivFun v)
  change n.val.val.val *ᵥ (∑ i, b.equivFun v i • b i) = n.val.val.val *ᵥ v at rep
  rw [← rep] at u
  rw [mulVec_sum] at u
  simp only [mulVec_smul,fun j => hb j n,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    Basis.equivFun_self,smul_eq_mul,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at u
  exact u.symm.trans (mul_comm _ _)


-- 一つの重み空間が全空間なら正規部分群はスカラー行列だけからなる。
omit [N.Normal] in
theorem sl3Weight_center (a : N → ℂ) (top : sl3Weight N a = ⊤) :
    N.map G.subtype ≤ sl3Center := by
  rintro _ ⟨n,hn,rfl⟩
  let m : N := ⟨n,hn⟩
  have ev (x : Vec3C) : n.val.val *ᵥ x = a m • x :=
    (show x ∈ sl3Weight N a by rw [top]; trivial) m
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  change (g.val * n.val.val) *ᵥ _ = (n.val.val * g.val) *ᵥ _
  rw [← mulVec_mulVec,← mulVec_mulVec,ev,ev,mulVec_smul]

-- 既約群の非スカラー正規部分群では、同じ重みを持つ非零ベクトルは比例する。
theorem sl3SmallWeights (irr : ¬ sl3Reducible G) (ns : ¬ N.map G.subtype ≤ sl3Center)
    (a : N → ℂ) {x y : Vec3C} (hx : x ∈ sl3Weight N a) (hy : y ∈ sl3Weight N a)
    (nx : x ≠ 0) (ny : y ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ x = c • y := by
  let W := sl3Weight N a
  have dim : finrank ℂ W = 1 := by
    have lt : ¬ 2 ≤ finrank ℂ W := fun d => ns (sl3Weight_center N a (sl3LargeWeight N irr a d))
    have nz : finrank ℂ W ≠ 0 := by
      intro e
      change x ∈ W at hx
      rw [Submodule.finrank_eq_zero.mp e,Submodule.mem_bot] at hx
      exact nx hx
    omega
  let u : W := ⟨y,hy⟩
  have un : u ≠ 0 := fun e => ny (congrArg Subtype.val e)
  have mem : (⟨x,hx⟩ : W) ∈ Submodule.span ℂ {u} := by
    rw [(finrank_eq_one_iff_of_ne_zero u un).mp dim]; trivial
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp mem
  have eq : x = c • y := congrArg Subtype.val e.symm
  exact ⟨c,by intro z; rw [z,zero_smul] at eq; exact nx eq,eq⟩

/-- 補題31の共通固有空間による場合分け。 -/
theorem sl3PrimitiveWeight [Finite G] (hp : sl3Primitive G) (a : N → ℂ)
    (v : Vec3C) (ne : v ≠ 0) (hv : v ∈ sl3Weight N a) :
    N.map G.subtype ≤ sl3Center := by
  by_contra ns
  obtain ⟨b,χ,hb⟩ := sl3WeightBasis N hp.1 a v ne hv
  have inj : Function.Injective χ := by
    intro i j eq
    by_contra ij
    have h : b i ∈ sl3Weight N (χ j) := eq ▸ hb i
    obtain ⟨c,_,e⟩ := sl3SmallWeights N hp.1 ns _ h (hb j) (b.ne_zero _) (b.ne_zero _)
    have u := congrFun (congrArg b.equivFun e) i
    simp only [map_smul,Pi.smul_apply,Basis.equivFun_self,ite_eq_right (Ne.symm ij),
      ite_true,smul_zero] at u
    exact one_ne_zero u
  apply hp.2
  refine ⟨b,fun g hg => ?_⟩
  let t : G := ⟨g,hg⟩
  have step (i : Fin 3) := sl3ShiftWeight_mem N t _ (hb i)
  have nz (i : Fin 3) : g.val *ᵥ b i ≠ 0 :=
    fun e => b.ne_zero i ((SpecialLinearGroup.toLin' g).injective
      (e.trans (map_zero (SpecialLinearGroup.toLin' g)).symm))
  choose f hf using fun i => sl3Weight_of_coord N b χ hb (step i) (nz i)
  have fi : Function.Injective f := by
    intro i j e
    apply inj
    have u := (hf i).trans ((congrArg χ e).trans (hf j).symm)
    funext n
    let m : N := ⟨t*n.val*t⁻¹,(inferInstance : N.Normal).conj_mem _ n.property t⟩
    have k : (⟨t⁻¹*m.val*t,by simpa using
        (inferInstance : N.Normal).conj_mem _ m.property t⁻¹⟩ : N) = n :=
      Subtype.ext (by simp [m,mul_assoc])
    have w := congrFun u m
    unfold sl3ShiftWeight at w
    rwa [k] at w
  refine ⟨Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩,fun i => ?_⟩
  exact sl3SmallWeights N hp.1 ns _ ((hf i) ▸ step i) (hb (f i)) (nz i) (b.ne_zero _)

/-- §3.5 p.49. 原始群の可約な正規部分群はスカラー行列のみからなる。 -/
theorem sl3ReducibleNormal_le_center [Finite G] (hp : sl3Primitive G)
    (hr : sl3Reducible (N.map G.subtype)) : N.map G.subtype ≤ sl3Center := by
  have : Finite (N.map G.subtype) := Set.finite_coe_iff.mpr
    ((Set.toFinite (N : Set G)).image G.subtype)
  obtain ⟨v,ne,hv⟩ := sl3Eigenvector_of_reducible _ hr
  choose a ha using fun n : N => hv n.val.val ⟨n.val,n.property,rfl⟩
  exact sl3PrimitiveWeight N hp a v ne ha

end
