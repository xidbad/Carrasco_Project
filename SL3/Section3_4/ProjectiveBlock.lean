import SL3.Section3_4.BinaryTwenty

/-! 2次行列群の射影像を SL(2,ℂ) に持ち上げる。 -/
open Matrix MatrixGroups Subgroup
noncomputable section

-- H の元のスカラー倍で行列式が1になるもの全体。
def sl3BinaryPreimage (H : Subgroup SL3BlockGL) : Subgroup SL(2, ℂ) where
  carrier := {g | ∃ x : H, ∃ c : ℂ, g.val = c • x.val.val}
  one_mem' := ⟨1,1,by rw [one_smul]; rfl⟩
  mul_mem' := by
    rintro g h ⟨x,c,u⟩ ⟨y,d,v⟩
    exact ⟨x*y,c*d,by rw [SpecialLinearGroup.coe_mul,u,v,Matrix.smul_mul,Matrix.mul_smul,smul_smul]; rfl⟩
  inv_mem' := by
    rintro g ⟨x,c,u⟩
    have nz : c ≠ 0 := by
      intro e
      have d := g.property
      rw [u,e,zero_smul,det_zero] at d
      exact zero_ne_one d
    refine ⟨x⁻¹,c⁻¹,?_⟩
    have h : g.val * (c⁻¹ • (x⁻¹).val.val) = 1 := by
      rw [u,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ nz,one_smul]
      exact congrArg (fun k : H => k.val.val) (mul_inv_cancel x)
    rw [← one_mul (c⁻¹ • _),← show (g⁻¹).val * g.val = 1 by
      rw [← SpecialLinearGroup.coe_mul,inv_mul_cancel,SpecialLinearGroup.coe_one],
      mul_assoc,h,mul_one]

-- 各射影元の持ち上げに使えるスカラーは有限個の冪根に限られる。
theorem sl3BinaryPreimageFinite (H : Subgroup SL3BlockGL) [Finite H] :
    Finite (sl3BinaryPreimage H) := by
  let K := sl3BinaryPreimage H
  let n := 2 * Nat.card H
  have nz : n ≠ 0 := mul_ne_zero (by decide) Nat.card_pos.ne'
  have f (g : K) : ∃ x : H, ∃ i : Fin n, g.val.val = sl3Root n ^ i.val • x.val.val := by
    obtain ⟨x,c,e⟩ := g.property
    have d := g.val.property
    rw [e,det_smul,Fintype.card_fin] at d
    have t : x.val.val.det ^ Nat.card H = 1 := by
      rw [← det_pow,show x.val.val ^ Nat.card H = 1 from
        congrArg (fun y : H => y.val.val) (orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard x)),det_one]
    have p : c ^ n = 1 := by
      have h := congrArg (fun a : ℂ => a ^ Nat.card H) d
      simpa only [mul_pow,t,mul_one,one_pow,← pow_mul] using h
    have r : IsPrimitiveRoot (sl3Root n) n := Complex.isPrimitiveRoot_exp n nz
    obtain ⟨i,hi,u⟩ := r.eq_pow_of_pow_eq_one p
    exact ⟨x,⟨i,hi⟩,by rw [e,← u]⟩
  choose x i e using f
  apply Finite.of_injective (fun g : K => (x g,i g))
  intro a b h
  obtain ⟨u,v⟩ := Prod.mk.inj h
  exact Subtype.ext (Subtype.ext (by rw [e a,e b,u,v]))
end
