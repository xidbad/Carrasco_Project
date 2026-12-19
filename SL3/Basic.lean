import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! 第3章 pp.29–34. 座標変換は常に部分群全体に対して一つ選ぶ。 -/
open Matrix
open scoped MatrixGroups

noncomputable section

abbrev SL3C := SL(3, ℂ)
abbrev Mat3C := Matrix (Fin 3) (Fin 3) ℂ
abbrev Vec3C := Fin 3 → ℂ

/-- 定義17、注意18 -/
theorem sl3_action (g : SL3C) (x y z : ℂ) :
    g.val *ᵥ ![x,y,z] = fun i => g.val i 0 * x + g.val i 1 * y + g.val i 2 * z := by
  ext i
  simp [mulVec, dotProduct, Fin.sum_univ_succ, add_assoc]

def sl3Conjugate (G : Subgroup SL3C) (P : SL3C) : Subgroup SL3C :=
  G.map (MulAut.conj P).toMonoidHom

def sl3UpToBasis (G : Subgroup SL3C) (p : Subgroup SL3C → Prop) : Prop :=
  ∃ P, p (sl3Conjugate G P)

/-- 定義24. 真の非零不変部分空間。 -/
def sl3Reducible (G : Subgroup SL3C) : Prop :=
  ∃ W : Submodule ℂ Vec3C, W ≠ ⊥ ∧ W ≠ ⊤ ∧
    ∀ g ∈ G, ∀ v ∈ W, g.val *ᵥ v ∈ W

/-- 定義26. 基底の張る3直線が置換される。 -/
def sl3LineSystem (G : Subgroup SL3C) : Prop :=
  ∃ b : Module.Basis (Fin 3) ℂ Vec3C, ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin 3),
    ∀ i, ∃ c : ℂ, c ≠ 0 ∧ g.val *ᵥ b i = c • b (σ i)

def sl3Imprimitive (G : Subgroup SL3C) := ¬ sl3Reducible G ∧ sl3LineSystem G
def sl3Primitive (G : Subgroup SL3C) := ¬ sl3Reducible G ∧ ¬ sl3LineSystem G

/-- 定義23. 自明な正規部分群と群全体を除く。 -/
def sl3HasNormal (G : Subgroup SL3C) (p : Subgroup SL3C → Prop) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ p (N.map G.subtype)

theorem sl3WeakClassification (G : Subgroup SL3C) :
    sl3Reducible G ∨ sl3Imprimitive G ∨
    (sl3Primitive G ∧ (sl3HasNormal G sl3Reducible ∨ sl3HasNormal G sl3Imprimitive ∨
      sl3HasNormal G sl3Primitive ∨ IsSimpleGroup G)) := by
  by_cases r : sl3Reducible G
  · exact .inl r
  by_cases m : sl3LineSystem G
  · exact .inr (.inl ⟨r,m⟩)
  refine .inr (.inr ⟨⟨r,m⟩, ?_⟩)
  by_cases h : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤
  · obtain ⟨N,hn,hb,ht⟩ := h
    by_cases a : sl3Reducible (N.map G.subtype)
    · exact .inl ⟨N,hn,hb,ht,a⟩
    by_cases b : sl3LineSystem (N.map G.subtype)
    · exact .inr (.inl ⟨N,hn,hb,ht,a,b⟩)
    exact .inr (.inr (.inl ⟨N,hn,hb,ht,a,b⟩))
  right; right; right
  have : Nontrivial G := by
    by_contra! hs
    apply r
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
      have eq : g = 1 := congrArg Subtype.val (Subsingleton.elim (⟨g,hg⟩ : G) 1)
      simpa [eq] using hv
  constructor
  intro N hn
  by_cases e : N = ⊥
  · exact .inl e
  exact .inr (by by_contra ht; exact h ⟨N,hn,e,ht⟩)

end
