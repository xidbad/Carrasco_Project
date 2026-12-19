import SL3.Section3_4.Model8

/-! §3.4.2　剰余類表示から共役類の代表元を求める。 -/
open Subgroup
noncomputable section

-- 各行の共役元は x, y, z の積。等式は8点上で個別に検証する。
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sl3ModelClasses (p : sl3Model8 → Prop)
    (conj : ∀ a b, p b → p (a*b*a⁻¹))
    (e : p 1) (z : p sl3Inv8) (y : p sl3Y) (w : p (sl3X*sl3Inv8))
    (x : p sl3X) (v : p sl3X⁻¹) (g : sl3Model8) : p g := by
  have h (a b c : sl3Model8) (hb : p b) (eq : a.val*b.val*a.val⁻¹ = c.val) : p c :=
    (show a*b*a⁻¹ = c from Subtype.ext eq) ▸ conj a b hb
  rcases sl3ModelWords g with ⟨i,hi,j,hj,rfl⟩|⟨a,i,hi,j,hj,rfl⟩
  · interval_cases j <;> interval_cases i
    · exact h (1) _ _ e (by decide)
    · exact h (1) _ _ x (by decide)
    · exact h (sl3Y) _ _ x (by decide)
    · exact h (sl3Y⁻¹) _ _ v (by decide)
    · exact h (sl3Y⁻¹) _ _ x (by decide)
    · exact h (sl3Y) _ _ v (by decide)
    · exact h (1) _ _ v (by decide)
    · exact h (1) _ _ y (by decide)
    · exact h (sl3X⁻¹) _ _ y (by decide)
    · exact h (sl3X⁻¹*sl3X⁻¹) _ _ y (by decide)
    · exact h (sl3Y⁻¹*sl3X) _ _ y (by decide)
    · exact h (sl3Y⁻¹*sl3X⁻¹) _ _ y (by decide)
    · exact h (sl3X*sl3X) _ _ y (by decide)
    · exact h (sl3X) _ _ y (by decide)
    · exact h (sl3Inv8) _ _ y (by decide)
    · exact h (sl3X*sl3X*sl3Inv8) _ _ y (by decide)
    · exact h (sl3Y⁻¹*sl3X*sl3Inv8) _ _ y (by decide)
    · exact h (sl3X⁻¹*sl3Inv8) _ _ y (by decide)
    · exact h (sl3X*sl3Inv8) _ _ y (by decide)
    · exact h (sl3Y⁻¹*sl3X⁻¹*sl3Inv8) _ _ y (by decide)
    · exact h (sl3X⁻¹*sl3X⁻¹*sl3Inv8) _ _ y (by decide)
  · apply conj
    interval_cases j <;> interval_cases i
    · exact h (1) _ _ z (by decide)
    · exact h (1) _ _ w (by decide)
    · exact h (sl3X⁻¹*sl3Inv8*sl3X⁻¹) _ _ y (by decide)
    · exact h (sl3X*sl3Y⁻¹*sl3X*sl3Inv8) _ _ x (by decide)
    · exact h (sl3X*sl3X*sl3Y⁻¹*sl3Inv8) _ _ v (by decide)
    · exact h (sl3X*sl3Inv8*sl3X) _ _ y (by decide)
    · exact h (sl3X*sl3Inv8*sl3X⁻¹*sl3Y⁻¹) _ _ w (by decide)
    · exact h (sl3Y⁻¹) _ _ z (by decide)
    · exact h (sl3Y⁻¹*sl3X⁻¹*sl3Inv8*sl3X⁻¹) _ _ y (by decide)
    · exact h (sl3X*sl3Y*sl3Inv8) _ _ v (by decide)
    · exact h (sl3X⁻¹*sl3Inv8*sl3X) _ _ w (by decide)
    · exact h (sl3Y⁻¹) _ _ w (by decide)
    · exact h (sl3X⁻¹*sl3Y*sl3Inv8) _ _ x (by decide)
    · exact h (sl3Y⁻¹*sl3X*sl3Inv8*sl3X) _ _ y (by decide)
    · exact h (sl3Y) _ _ z (by decide)
    · exact h (sl3X⁻¹*sl3X⁻¹*sl3X⁻¹*sl3Inv8) _ _ v (by decide)
    · exact h (sl3Y) _ _ w (by decide)
    · exact h (sl3Y*sl3X*sl3Inv8*sl3X) _ _ y (by decide)
    · exact h (sl3Y*sl3X⁻¹*sl3Inv8*sl3X⁻¹) _ _ y (by decide)
    · exact h (sl3X*sl3Inv8*sl3X*sl3Y⁻¹) _ _ w (by decide)
    · exact h (sl3X*sl3X*sl3X*sl3Inv8) _ _ x (by decide)

theorem sl3ModelFour : orderOf (sl3X*sl3Inv8) = 4 := by
  apply (orderOf_eq_iff (by decide : 0 < 4)).mpr
  constructor
  · apply Subtype.ext
    simp only [coe_pow,coe_mul,coe_one,sl3X,sl3Inv8]
    decide
  · intro i hi pos h
    have v := congrArg Subtype.val h
    simp only [coe_pow,coe_mul,coe_one,sl3X,sl3Inv8] at v
    interval_cases i <;> revert v <;> decide

theorem sl3ModelInvFour : ∃ a : sl3Model8, a*(sl3X*sl3Inv8)*a⁻¹ = (sl3X*sl3Inv8)⁻¹ := by
  refine ⟨sl3X⁻¹*sl3Y*sl3Inv8*sl3X,Subtype.ext ?_⟩
  simp only [coe_mul,coe_inv,sl3X,sl3Y,sl3Inv8]
  decide

end
