import Mathlib.GroupTheory.PGroup
import SL3.Common.Diagonal
import SL3.Common.Extensions
import SL3.Common.NormalReduction

/-! §§3.1, 3.4. 可換群の同時対角化と、二つの対角成分が一致する元の存在。 -/
open Matrix Subgroup Module
noncomputable section

-- 指定した行列すべてが各ベクトルをそのスカラー倍に移すようなベクトルの集合を定める。
def sl3CommonVectors (K : Set SL3C) : Set Vec3C :=
  {v | ∀ g ∈ K, ∃ a : ℂ, g.val *ᵥ v = a • v}

-- 可換群の有限個の元について、非零の不変部分空間内に共通固有ベクトルを取れる。
theorem sl3CommonVector {G : Subgroup SL3C} (c : ∀ x ∈ G, ∀ y ∈ G, x*y = y*x)
    {s : Set SL3C} (hf : s.Finite) (le : s ⊆ G) (W : Submodule ℂ Vec3C)
    (ne : W ≠ ⊥) (hw : sl3Stable G W) :
    ∃ v ∈ W, v ≠ 0 ∧ v ∈ sl3CommonVectors s := by
  induction s, hf using Set.Finite.induction_on generalizing W with
  | empty =>
    obtain ⟨v,hv,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    exact ⟨v,hv,n,by simp [sl3CommonVectors]⟩
  | @insert g s _ _ ih =>
    have hg := le (Set.mem_insert g s)
    have : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).mpr ne
    let f : Module.End ℂ W := g.val.mulVecLin.restrict (show ∀ v ∈ W, g.val.mulVecLin v ∈ W from hw _ hg)
    obtain ⟨a,ha⟩ := f.exists_eigenvalue
    let U := W ⊓ Module.End.eigenspace g.val.mulVecLin a
    have u : U ≠ ⊥ := by
      obtain ⟨v,hv,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
      have m : v.val ∈ U := ⟨v.property,Module.End.mem_eigenspace_iff.mpr
        (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv))⟩
      intro e
      rw [e,Submodule.mem_bot] at m
      exact n (Subtype.ext m)
    have hu : sl3Stable G U := by
      intro k hk v hv
      refine ⟨hw k hk _ hv.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
      have h : g.val *ᵥ v = a • v := Module.End.mem_eigenspace_iff.mp hv.2
      change g.val *ᵥ (k.val *ᵥ v) = a • (k.val *ᵥ v)
      rw [mulVec_mulVec,← SpecialLinearGroup.coe_mul,c _ hg _ hk,
        SpecialLinearGroup.coe_mul,← mulVec_mulVec,h,mulVec_smul]
    obtain ⟨v,hv,n,m⟩ := ih (fun _ h => le (.inr h)) U u hu
    refine ⟨v,hv.1,n,?_⟩
    rintro k (rfl|hk)
    · exact ⟨a,Module.End.mem_eigenspace_iff.mp hv.2⟩
    exact m _ hk

-- 有限可換部分群の全元を行列式 1 の同じ行列で同時対角化する。
theorem sl3SimultaneousDiagonal {G : Subgroup SL3C} [Finite G]
    (c : ∀ x ∈ G, ∀ y ∈ G, x*y = y*x) :
    ∃ P : SL3C, ∀ g ∈ G, ∃ a : Vec3C, (P*g*P⁻¹).val = diagonal a := by
  classical
  let V := sl3CommonVectors G
  let W := Submodule.span ℂ V
  have s : sl3Stable G W := by
    intro g hg v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a,e⟩ := hv g hg
      rw [e]; exact W.smul_mem a (Submodule.subset_span hv)
    | zero => simp
    | add x y _ _ a b => rw [mulVec_add]; exact W.add_mem a b
    | smul r x _ a => rw [mulVec_smul]; exact W.smul_mem _ a
  obtain ⟨U,h,hu⟩ := sl3InvariantComplement G W s
  have top : W = ⊤ := by
    by_contra n
    have ne : U ≠ ⊥ := by intro e; exact n (by simpa [e] using h.sup_eq_top)
    obtain ⟨v,hv,nv,m⟩ := sl3CommonVector c (Set.toFinite _) (Set.Subset.refl _) U ne hu
    exact nv (Submodule.disjoint_def.mp h.disjoint v (Submodule.subset_span m) hv)
  obtain ⟨s,hs,he,li⟩ := exists_linearIndependent ℂ V
  have fin := li.finite
  let := Fintype.ofFinite s
  have sp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : s → Vec3C)) := by
    rw [Subtype.range_coe,he]; exact top.ge
  let B := Basis.mk li sp
  have card : Fintype.card s = 3 := by rw [← finrank_eq_card_basis B]; simp [Vec3C]
  let b := B.reindex (Fintype.equivFinOfCardEq card)
  have hb (i : Fin 3) : b i ∈ V := by
    unfold b; rw [Basis.reindex_apply,Basis.mk_apply]; exact hs (Subtype.property _)
  obtain ⟨P,he⟩ := sl3Coordinates b
  refine ⟨P,fun g hg => ?_⟩
  choose a ha using fun i => hb i g hg
  refine ⟨a,?_⟩
  ext i j
  rw [he,ha,map_smul,Pi.smul_apply,Basis.equivFun_self,diagonal_apply]
  by_cases e : i = j
  · simp [e]
  simp [e,Ne.symm e]

-- 有限可換部分群は基底変換によって A 型になる。
theorem sl3AbelianTypeA {G : Subgroup SL3C} [Finite G]
    (c : ∀ x ∈ G, ∀ y ∈ G, x*y = y*x) : sl3UpToBasis G sl3TypeA := by
  obtain ⟨P,h⟩ := sl3SimultaneousDiagonal c
  refine ⟨P,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨a,e⟩ := h _ hg
  refine ⟨a 0,a 1,a 2,?_⟩
  change (P*g*P⁻¹).val = _
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal]

/-- p.48. 位数 p² の非巡回群では対角成分の比が同じ二元を選べる。 -/
theorem sl3RepeatedMultiplier {p : ℕ} [Fact p.Prime] (K : Subgroup SL3C)
    (card : Nat.card K = p^2) (exp : ∀ g ∈ K, g^p = 1) :
    ∃ g ∈ K, g ≠ 1 ∧ ∃ (P : SL3C) (a b : ℂ), (P*g*P⁻¹).val = diagonal ![a,a,b] := by
  classical
  have hp := (Fact.out : p.Prime)
  have := sl3FiniteCard card (pow_pos hp.pos _)
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq card
  have c (x : SL3C) (hx : x ∈ K) (y : SL3C) (hy : y ∈ K) : x*y = y*x :=
    congrArg Subtype.val (mul_comm' (⟨x,hx⟩ : K) ⟨y,hy⟩)
  obtain ⟨P,h⟩ := sl3SimultaneousDiagonal c
  let f := (MulAut.conj P).toMonoidHom.comp K.subtype
  choose a ha using fun g : K => h _ g.property
  have d (g : K) : (f g).val = diagonal (a g) := ha g
  have power (g : K) (i : Fin 3) : a g i ^ p = 1 := by
    have eq := congrArg Subtype.val
      (show f g ^ p = 1 by rw [← map_pow,show g^p = 1 from Subtype.ext (exp _ g.property),map_one])
    rw [SpecialLinearGroup.coe_pow,d,diagonal_pow,SpecialLinearGroup.coe_one] at eq
    simpa using congrFun (congrFun eq i) i
  have nz (g : K) (i : Fin 3) : a g i ≠ 0 := by
    intro e
    have b := power g i
    rw [e,zero_pow hp.ne_zero] at b
    exact zero_ne_one b
  have r : IsPrimitiveRoot (sl3Root p) p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have : NeZero p := ⟨hp.ne_zero⟩
  choose i hi he using fun g : K => r.eq_pow_of_pow_eq_one
    (show (a g 0 / a g 1)^p = 1 by rw [div_pow,power,power,div_one])
  let tag (g : K) : Fin p := ⟨i g,hi g⟩
  let := Fintype.ofFinite K
  have lt : Fintype.card (Fin p) < Fintype.card K := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,card,sq]
    exact lt_mul_of_one_lt_right hp.pos hp.one_lt
  obtain ⟨g,k,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt tag lt
  have same : a g 0 / a g 1 = a k 0 / a k 1 := by
    rw [← he,← he,show i g = i k from congrArg Fin.val e]
  let x := g*k⁻¹
  have mul : (fun j => a x j*a k j) = a g := by
    apply Matrix.diagonal_injective
    rw [← diagonal_mul_diagonal,← d,← d,← d,← SpecialLinearGroup.coe_mul,← map_mul]
    simp [x]
  have eq := (div_eq_div_iff (nz g 1) (nz k 1)).mp same
  rw [← mul] at eq
  have u : a x 0 = a x 1 := by
    apply mul_right_cancel₀ (mul_ne_zero (nz k 0) (nz k 1))
    linear_combination eq
  refine ⟨x.val,x.property,fun h => ne (mul_inv_eq_one.mp (Subtype.ext h : x = 1)),P,
    a x 0,a x 2,?_⟩
  rw [ha]
  congr 1
  funext j
  fin_cases j <;> first | rfl | exact u.symm

-- 位数 9 で全元の三乗が単位元なら、非自明なスカラー行列を含む。
theorem sl3NineScalar {K : Subgroup SL3C} (card : Nat.card K = 9)
    (exp : ∀ g ∈ K, g^3 = 1) : ∃ g ∈ K, g ≠ 1 ∧ g ∈ sl3Center := by
  obtain ⟨g,hg,ne,P,a,b,d⟩ := sl3RepeatedMultiplier (p := 3) K card exp
  have e : (P*g*P⁻¹)^3 = 1 := by
    change (MulAut.conj P g)^3 = 1
    rw [← map_pow,exp _ hg,map_one]
  have t := congrArg (fun y : SL3C => y.val 0 0) e
  simp only [SpecialLinearGroup.coe_pow,d,diagonal_pow,diagonal_apply_eq,Pi.pow_apply,
    SpecialLinearGroup.coe_one,one_apply_eq] at t
  change a^3 = 1 at t
  have det := (P*g*P⁻¹).property
  rw [d,det_diagonal] at det
  have h : a*a*b = 1 := by simpa [Fin.prod_univ_succ,mul_assoc] using det
  have eq : b = a := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h)
    (by rw [h,← sq,← pow_succ,t])
  have m := sl3ScalarDiag d (by intro i; fin_cases i <;> first | rfl | exact eq)
  have w : P⁻¹*(P*g*P⁻¹)*P ∈ sl3Center := by
    rw [mem_center_iff.mp m P⁻¹,mul_assoc,inv_mul_cancel,mul_one]; exact m
  exact ⟨g,hg,ne,by simpa [mul_assoc] using w⟩

end
