import SL3.Common.Center

/-! §§3.3、3.4、3.6　対角行列の中心化群とスカラー行列の判定。 -/
open Subgroup Matrix
noncomputable section

-- 対角成分が相異なる対角行列と可換な行列は対角行列である。
theorem sl3DiagonalCentralizer {g x : SL3C} {d : Vec3C} (diag : x.val = diagonal d)
    (inj : Function.Injective d) (e : g*x = x*g) :
    ∃ a : Vec3C, g.val = diagonal a := by
  refine ⟨fun i => g.val i i,?_⟩
  ext i j
  by_cases h : i = j
  · subst j; simp
  rw [diagonal_apply_ne _ h]
  by_contra ne
  have a := congrArg (fun v : SL3C => v.val i j) e
  simp only [SpecialLinearGroup.coe_mul,diag,mul_diagonal,diagonal_mul] at a
  exact h (inj (mul_left_cancel₀ ne (a.trans (mul_comm _ _))).symm)

-- すべての対角成分が等しい対角行列は SL(3, ℂ) の中心に属する。
theorem sl3ScalarDiag {g : SL3C} {a : Vec3C} (d : g.val = diagonal a)
    (h : ∀ i, a i = a 0) : g ∈ sl3Center := by
  apply mem_center_iff.mpr
  intro k
  apply Subtype.ext
  ext i j
  simp only [SpecialLinearGroup.coe_mul,d,mul_diagonal,diagonal_mul,h i,h j,mul_comm]

end
