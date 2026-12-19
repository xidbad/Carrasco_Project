import SL2.Section2_1.Involutions

/-! # §2.2 Step 2　単位球面上の作用、回転の固定点と極の有限性 -/

open Matrix MatrixGroups Quaternion MulAction

noncomputable section

/-- 単位球面を単位純虚四元数で表す。 -/
abbrev Sphere := {x : ℍ[ℝ] // x.re = 0 ∧ Quaternion.normSq x = 1}

-- 純虚四元数の座標に回転行列を作用させて球面上の点に戻す。
def rotate (g : SO 3) (x : Sphere) : Sphere :=
  ⟨ofVec (g.val *ᵥ toVec x.val), ofVec_re _, by
    obtain ⟨q,rfl⟩ := hMat_surjective g
    rw [hMat_apply_eq_conj q _ x.property.1, r_q, ofVec_toVec (conj_re q.val _ x.property.1)]
    simp [Quaternion.normSq_star, unitQuaternion_normSq, x.property.2]⟩

-- 回転行列による球面上の作用を定める。
instance : MulAction (SO 3) Sphere where
  smul := rotate
  one_smul x := by
    apply Subtype.ext
    change ofVec ((1 : Matrix _ _ ℝ) *ᵥ toVec x.val) = x.val
    rw [one_mulVec, ofVec_toVec x.property.1]
  mul_smul g h x := by
    apply Subtype.ext
    change ofVec ((g.val * h.val) *ᵥ toVec x.val) =
      ofVec (g.val *ᵥ toVec (ofVec (h.val *ᵥ toVec x.val)))
    rw [toVec_ofVec, mulVec_mulVec]

-- 回転が点を固定することと、対応する四元数がその点と可換なことは同値である。
theorem fixed_iff (q : U) (x : Sphere) :
    hMat q • x = x ↔ q.val * x.val = x.val * q.val := by
  rw [Subtype.ext_iff]
  change ofVec ((hMat q).val *ᵥ toVec x.val) = x.val ↔ _
  rw [hMat_apply_eq_conj q _ x.property.1, r_q, ofVec_toVec (conj_re q.val _ x.property.1)]
  constructor
  · intro h
    simpa only [mul_assoc, Quaternion.star_mul_self, unitQuaternion_normSq, Quaternion.coe_one,
      mul_one] using congrArg (fun a => a * q.val) h
  · intro h
    rw [h, mul_assoc, Quaternion.self_mul_star, unitQuaternion_normSq, Quaternion.coe_one, mul_one]

-- 球面上の点を表す単位純虚四元数の二乗は −1 である。
theorem sphere_sq (x : Sphere) : x.val * x.val = -1 := by
  have h := Quaternion.self_mul_star x.val
  rw [star_eq_neg.mpr x.property.1, mul_neg, x.property.2, Quaternion.coe_one] at h
  simpa using congrArg Neg.neg h

-- 単位球面上の点を表す四元数は零ではない。
theorem sphere_ne (x : Sphere) : x.val ≠ 0 := by
  intro h
  have := x.property.2
  simp [h] at this

/-- 恒等回転以外の固定点は回転軸と球面の交点のちょうど2点。 -/
theorem two_poles (g : SO 3) (hg : g ≠ 1) :
    ∃ x y : Sphere, x ≠ y ∧ y.val = -x.val ∧
      ∀ z : Sphere, g • z = z ↔ z = x ∨ z = y := by
  obtain ⟨q,rfl⟩ := hMat_surjective g
  have hn : imagNorm q.val ≠ 0 := by
    intro h
    have hr := unitQuaternion_coordinate_equation q
    have hs := Real.sq_sqrt (show 0 ≤ q.val.imI ^ 2 + q.val.imJ ^ 2 + q.val.imK ^ 2 by positivity)
    unfold imagNorm at h
    rw [h] at hs
    apply hg
    apply Subtype.ext
    apply (conjMatrix_eq_one_iff (isUnitQ_of_mem_U q)).mpr
    have h1 : q.val.re ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp h1 with h2 | h2
    · left; apply Quaternion.ext <;> simp [h2] <;> nlinarith [sq_nonneg q.val.imI,
        sq_nonneg q.val.imJ, sq_nonneg q.val.imK]
    · right; apply Quaternion.ext <;> simp [h2] <;> nlinarith [sq_nonneg q.val.imI,
        sq_nonneg q.val.imJ, sq_nonneg q.val.imK]
  let x : Sphere := ⟨quaternionAxis q, quaternionAxis_re q, quaternionAxis_normSq q hn⟩
  let y : Sphere := ⟨-x.val, by simp [x.property.1], by rw [normSq_neg,x.property.2]⟩
  have hc (z : Sphere) (hz : q.val * z.val = z.val * q.val) : x.val * z.val = z.val * x.val := by
    change ((imagNorm q.val)⁻¹ • q.val.im) * z.val = z.val * ((imagNorm q.val)⁻¹ • q.val.im)
    rw [smul_mul_assoc, mul_smul_comm, ← Quaternion.sub_re_self, sub_mul, mul_sub, hz,
      Quaternion.coe_commutes]
  have he : q.val * x.val = x.val * q.val := by
    change q.val * ((imagNorm q.val)⁻¹ • q.val.im) = ((imagNorm q.val)⁻¹ • q.val.im) * q.val
    rw [smul_mul_assoc, mul_smul_comm, ← Quaternion.sub_re_self, sub_mul, mul_sub,
      Quaternion.coe_commutes]
  refine ⟨x,y,?_,rfl,fun z => ?_⟩
  · intro h
    have heq : x.val = -x.val := congrArg Subtype.val h
    apply sphere_ne x
    simp only [Quaternion.ext_iff, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] at heq
    apply Quaternion.ext <;> simp <;> linarith
  rw [fixed_iff]
  constructor
  · intro h
    have p : (z.val - x.val) * (z.val + x.val) = 0 := by
      rw [sub_mul, mul_add, mul_add, hc z h, sphere_sq, sphere_sq, add_comm, sub_self]
    rcases mul_eq_zero.mp p with h' | h'
    · exact .inl (Subtype.ext (sub_eq_zero.mp h'))
    · exact .inr (Subtype.ext (eq_neg_of_add_eq_zero_left h'))
  · rintro (rfl | rfl)
    · exact he
    · change q.val * -x.val = -x.val * q.val
      rw [mul_neg, neg_mul, he]

variable (K : Subgroup (SO 3))

/-- 非自明な安定化群を持つ点だけを集める。 -/
def poles : SubMulAction K Sphere where
  carrier := {x | ∃ g : K, g ≠ 1 ∧ g • x = x}
  smul_mem' a x := by
    rintro ⟨g,hg,h⟩
    exact ⟨a * g * a⁻¹, by simpa [mul_inv_eq_one, mul_eq_left] using hg,
      by rw [mul_smul, inv_smul_smul, mul_smul,h]⟩

-- 非自明な回転が極の集合の中で固定する点はちょうど2個ある。
theorem pole_pair (g : K) (hg : g ≠ 1) :
    ∃ x y : poles K, x ≠ y ∧ fixedBy (poles K) g = {x,y} := by
  obtain ⟨x,y,hxy,_,h⟩ := two_poles g.val (fun he => hg (Subtype.ext he))
  let a : poles K := ⟨x,g,hg,(h x).mpr (.inl rfl)⟩
  let b : poles K := ⟨y,g,hg,(h y).mpr (.inr rfl)⟩
  refine ⟨a,b,fun e => hxy (congrArg Subtype.val e),?_⟩
  ext z
  change g • z = z ↔ z = a ∨ z = b
  rw [Subtype.ext_iff, Subtype.ext_iff (a1 := z) (a2 := a), Subtype.ext_iff (a1 := z) (a2 := b)]
  exact h z.val

variable [Finite K]

-- 有限回転群の極の集合は有限である。
instance finitePoles : Finite (poles K) := by
  have h : Set.Finite (⋃ g : {g : K // g ≠ 1}, fixedBy (poles K) g.val) := by
    apply Set.finite_iUnion
    intro g
    obtain ⟨x,y,_,he⟩ := pole_pair K g g.property
    rw [he]
    exact (Set.finite_singleton y).insert x
  apply Set.finite_univ_iff.mp
  apply h.subset
  intro x _
  obtain ⟨g,hg,he⟩ := x.property
  exact Set.mem_iUnion.mpr ⟨⟨g,hg⟩,Subtype.ext he⟩

end
