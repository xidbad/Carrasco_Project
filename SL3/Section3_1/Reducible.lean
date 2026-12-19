import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import SL3.Common.BasisChange
import SL3.Section3_1.Intransitive

/-! 注意11・定理34 (p.41). 命題10の平均内積で直交補空間が不変になる。 -/
open Matrix Module Complex
noncomputable section

-- 部分空間 W が群の各元の作用で保たれることを表す。
def sl3Stable (G : Subgroup SL3C) (W : Submodule ℂ Vec3C) :=
  ∀ g ∈ G, ∀ v ∈ W, g.val *ᵥ v ∈ W

section
variable (G : Subgroup SL3C) [Finite G]
-- 平均内積の和を取るために有限群の元を列挙できるようにする。
local instance : Fintype G := Fintype.ofFinite G

-- 標準エルミート内積を有限群の作用で平均する。
def sl3Avg (u v : Vec3C) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, (g.val.val *ᵥ u) ⬝ᵥ star (g.val.val *ᵥ v)

-- 平均内積は二つの引数に同じ群元を作用させても変わらない。
theorem sl3Avg_invariant (g : G) (u v : Vec3C) :
    sl3Avg G (g.val.val *ᵥ u) (g.val.val *ᵥ v) = sl3Avg G u v := by
  unfold sl3Avg
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight g)]
  simp [mulVec_mulVec]

-- 自身との平均内積の実部は非負である。
theorem sl3Avg_nonneg (x : Vec3C) : 0 ≤ (sl3Avg G x x).re := by
  simp [sl3Avg]
  apply mul_nonneg
  · positivity
  · apply Finset.sum_nonneg
    intro g _
    simp [dotProduct,Fin.sum_univ_succ]; nlinarith

-- 自身との平均内積が零になるベクトルは零ベクトルだけである。
theorem sl3Avg_definite (x : Vec3C) (h : sl3Avg G x x = 0) : x = 0 := by
  by_contra hn
  revert h
  refine ne_of_apply_ne Complex.re ?_
  simp [sl3Avg]
  refine' ne_of_gt (lt_of_lt_of_le _ (Finset.single_le_sum (fun g _ => _) (Finset.mem_univ 1)))
  · simp [dotProduct,Fin.sum_univ_succ]
    exact not_le.mp fun h' => hn <| by
      ext i; fin_cases i <;> norm_num [Complex.ext_iff] <;> constructor <;> nlinarith
  · simp [dotProduct,Fin.sum_univ_succ]; nlinarith

-- 平均内積から ℂ³ の内積空間構造を構成するためのデータを定める。
abbrev sl3AvgCore : InnerProductSpace.Core ℂ Vec3C where
  inner := fun u v => sl3Avg G v u
  conj_inner_symm := by intros; simp [sl3Avg,dotProduct,mul_comm]
  re_inner_nonneg := sl3Avg_nonneg G
  add_left := by intros; simp [sl3Avg,mulVec_add,Finset.sum_add_distrib,mul_add]
  smul_left := by intros; simp [sl3Avg,mulVec_smul,← Finset.mul_sum,mul_left_comm]
  definite := sl3Avg_definite G

-- 有限群の不変部分空間に対して群作用で保たれる補空間を得る。
theorem sl3InvariantComplement (W : Submodule ℂ Vec3C) (hw : sl3Stable G W) :
    ∃ U : Submodule ℂ Vec3C, IsCompl W U ∧ sl3Stable G U := by
  let := (sl3AvgCore G).toNormedAddCommGroup
  let := InnerProductSpace.ofCore (sl3AvgCore G).toCore
  have compl {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] (U : Submodule ℂ E) : IsCompl U Uᗮ := by
    let : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
    exact U.isCompl_orthogonal
  refine ⟨Wᗮ,compl W,?_⟩
  intro g hg v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  have hh := hv _ (hw g⁻¹ (G.inv_mem hg) u hu)
  change sl3Avg G (g.val *ᵥ v) u = 0
  change sl3Avg G v ((g⁻¹).val *ᵥ u) = 0 at hh
  have eq := sl3Avg_invariant G ⟨g,hg⟩ v ((g⁻¹).val *ᵥ u)
  have id : g.val *ᵥ ((g⁻¹).val *ᵥ u) = u := by
    rw [mulVec_mulVec]; change (g*g⁻¹).val *ᵥ u = u; simp
  have ee := (show sl3Avg G (g.val *ᵥ v) (g.val *ᵥ ((g⁻¹).val *ᵥ u)) = 0 from eq.trans hh)
  rwa [id] at ee

end

-- 一つの複素数と2次元ベクトルを3次元ベクトルにまとめる線形同型を定める。
def sl3Join : (ℂ × (Fin 2 → ℂ)) ≃ₗ[ℂ] Vec3C where
  toFun x := ![x.1,x.2 0,x.2 1]
  invFun v := (v 0,![v 1,v 2])
  left_inv x := by ext i <;> first | rfl | fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

-- 不変部分空間に適合した基底を用いて非推移性を示す。
set_option maxHeartbeats 800000 in
theorem sl3BlockBasis {G : Subgroup SL3C} (W U : Submodule ℂ Vec3C)
    (hw : sl3Stable G W) (hu : sl3Stable G U) (hc : IsCompl W U)
    (dw : finrank ℂ W = 1) (du : finrank ℂ U = 2) :
    sl3Intransitive G := by
  let a : W ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ (by simp [dw])
  let d : U ≃ₗ[ℂ] (Fin 2 → ℂ) := LinearEquiv.ofFinrankEq _ _ (by simp [du])
  let f := (W.prodEquivOfIsCompl U hc).symm
  let b := Basis.ofEquivFun ((f.trans (a.prodCongr d)).trans sl3Join)
  have wm (v : Vec3C) : v ∈ W ↔ b.equivFun v 1 = 0 ∧ b.equivFun v 2 = 0 := by
    rw [← W.prodEquivOfIsCompl_symm_apply_snd_eq_zero U hc]
    unfold b
    rw [Basis.equivFun_ofEquivFun]
    change (f v).2 = 0 ↔ d (f v).2 0 = 0 ∧ d (f v).2 1 = 0
    constructor
    · intro e; simp [e]
    · rintro ⟨e,k⟩
      apply d.injective
      rw [map_zero]
      ext i; fin_cases i <;> assumption
  have um (v : Vec3C) : v ∈ U ↔ b.equivFun v 0 = 0 := by
    rw [← W.prodEquivOfIsCompl_symm_apply_fst_eq_zero U hc]
    unfold b
    rw [Basis.equivFun_ofEquivFun]
    change (f v).1 = 0 ↔ a (f v).1 = 0
    simp
  obtain ⟨P,hp⟩ := sl3Coordinates b
  refine ⟨P,.inr ?_⟩
  rintro _ ⟨g,hg,rfl⟩
  have l := (wm _).mp (hw g hg (b 0) ((wm _).mpr (by rw [Basis.equivFun_self,Basis.equivFun_self]; constructor <;> rfl)))
  have m := (um _).mp (hu g hg (b 1) ((um _).mpr (by rw [Basis.equivFun_self]; rfl)))
  have n := (um _).mp (hu g hg (b 2) ((um _).mpr (by rw [Basis.equivFun_self]; rfl)))
  let A := (P*g*P⁻¹).val
  refine ⟨A 0 0,A 1 1,A 1 2,A 2 1,A 2 2,?_⟩
  change (P*g*P⁻¹).val = _
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | (rw [hp]; first | exact l.1 | exact l.2 | exact m | exact n)

/-- 定理34 の3次元の場合。 -/
theorem sl3Theorem34 (G : Subgroup SL3C) [Finite G] (h : sl3Reducible G) :
    sl3Intransitive G := by
  obtain ⟨W,hb,ht,hw⟩ := h
  obtain ⟨U,hc,hu⟩ := sl3InvariantComplement G W hw
  have hw' : finrank ℂ W ≠ 0 := mt Submodule.finrank_eq_zero.mp hb
  have hu' : finrank ℂ U ≠ 0 := by
    intro e
    have u := hc.sup_eq_top
    rw [Submodule.finrank_eq_zero.mp e, sup_bot_eq] at u
    exact ht u
  have dim := Submodule.finrank_add_eq_of_isCompl hc
  rw [show finrank ℂ Vec3C = 3 by simp [Vec3C]] at dim
  by_cases d : finrank ℂ W = 1
  · exact sl3BlockBasis W U hw hu hc d (by omega)
  exact sl3BlockBasis U W hu hw hc.symm (by omega) (by omega)

end
