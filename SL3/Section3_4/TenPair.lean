import SL3.Section3_4.ProjectiveBlock

/-! 位数10の元の4乗と5乗がともに非可換な組を排除する。 -/
open Matrix MatrixGroups Subgroup
noncomputable section
set_option maxHeartbeats 600000

-- n乗が1の行列を行列式1に補正すると2n乗が1となる。
theorem sl3LiftPower {n : ℕ} {H : Subgroup SL3BlockGL} (x : SL3BlockGL) (m : x ∈ H) (h : x^n = 1) :
    ∃ g : sl3BinaryPreimage H, g^(2*n) = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ g.val.val = c • x.val := by
  obtain ⟨c,e⟩ := IsAlgClosed.exists_pow_nat_eq x.val.det⁻¹ (by decide : 0 < 2)
  have nz := GeneralLinearGroup.det_ne_zero x
  have nc : c ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide : 2 ≠ 0)] at e
    exact inv_ne_zero nz e.symm
  let g : SL(2, ℂ) := ⟨c • x.val,by rw [det_smul,Fintype.card_fin,e,inv_mul_cancel₀ nz]⟩
  refine ⟨⟨g,⟨x,m⟩,c,rfl⟩,?_,c,nc,rfl⟩
  have a : x.val^n = 1 := by rw [← Units.val_pow_eq_pow_val,h]; rfl
  have b : c^(2*n) = 1 := by
    rw [pow_mul,e,inv_pow,← det_pow,a,det_one,inv_one]
  apply Subtype.ext
  apply Subtype.ext
  rw [Subgroup.coe_pow,SpecialLinearGroup.coe_pow]
  change (c • x.val)^(2*n) = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [smul_pow,b,one_smul,Nat.mul_comm 2 n,pow_mul,a,one_pow]

-- スカラー倍による補正は各冪の非可換性を保つ。
theorem sl3LiftNoncomm {H : Subgroup SL3BlockGL} {g h : sl3BinaryPreimage H}
    {x y : SL3BlockGL} {c d : ℂ} (nc : c ≠ 0) (nd : d ≠ 0)
    (u : g.val.val = c • x.val) (v : h.val.val = d • y.val) (k : ℕ)
    (ne : x^k*y^k ≠ y^k*x^k) : g^k*h^k ≠ h^k*g^k := by
  intro eq
  have t := congrArg (fun a : sl3BinaryPreimage H => a.val.val) eq
  change g.val.val^k*h.val.val^k = h.val.val^k*g.val.val^k at t
  rw [u,v,smul_pow,smul_pow,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,smul_smul,mul_comm (d^k)] at t
  apply ne
  apply Units.ext
  exact smul_right_injective _ (mul_ne_zero (pow_ne_zero k nc) (pow_ne_zero k nd)) t

-- 4乗が非可換なら、5乗の一方は他の5乗と可換になる。
theorem sl3TenPair {H : Subgroup SL3BlockGL} [Finite H] {x y : SL3BlockGL}
    (a : x ∈ H) (b : y ∈ H) (p : x^10 = 1) (q : y^10 = 1)
    (ne : x^4*y^4 ≠ y^4*x^4) : x^5*y^5 = y^5*x^5 := by
  have := sl3BinaryPreimageFinite H
  obtain ⟨g,u,c,nc,e⟩ := sl3LiftPower x a p
  obtain ⟨h,v,d,nd,f⟩ := sl3LiftPower y b q
  change g^20 = 1 at u
  change h^20 = 1 at v
  have four := sl3LiftNoncomm nc nd e f 4 ne
  by_contra bad
  have five := sl3LiftNoncomm nc nd e f 5 bad
  have no4 : ¬ orderOf g ∣ 4 := by
    intro t
    apply four
    rw [orderOf_dvd_iff_pow_eq_one.mp t,one_mul,mul_one]
  have no10 : ¬ orderOf g ∣ 10 := by
    intro t
    apply five
    by_cases s : g^5 = 1
    · rw [s,one_mul,mul_one]
    let w := (g^5).val
    have sqw : w*w = 1 := congrArg Subtype.val (show g^5*g^5 = 1 by
      rw [← pow_add]; exact orderOf_dvd_iff_pow_eq_one.mp t)
    have r := eq_neg_one_of_det_one_of_sq_eq_one w.val w.property
      (congrArg Subtype.val sqw) (fun eq => s (Subtype.ext (Subtype.ext eq)))
    refine Subtype.ext (Subtype.ext ?_)
    change w.val*(h^5).val.val = (h^5).val.val*w.val
    rw [r,neg_mul,mul_neg,one_mul,mul_one]
  have o : orderOf g = 20 := by
    have t := orderOf_dvd_iff_pow_eq_one.mpr u
    have l := Nat.le_of_dvd (by decide : 0 < 20) t
    have tab : ∀ k : Fin 21, k.val ∣ 20 → ¬ k.val ∣ 4 → ¬ k.val ∣ 10 → k.val = 20 := by decide
    exact tab ⟨_,Nat.lt_succ_of_le l⟩ t no4 no10
  exact sl3BinaryNoTwenty _ (g^4) (h^4) (by rw [← pow_mul]; exact u)
    (by rw [← pow_mul]; exact v) four g o
end
