import SL2.Common.CircleMaps

/-! # §2.2 Step 1　複素座標から回転へ -/

open Matrix MatrixGroups Quaternion MulAction

noncomputable section

/-- 各成分を複素共役に移す自己同型。 -/
def conjugate : SL(2, ℂ) ≃* SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.mapEquiv (Fin 2) (starRingAut : ℂ ≃+* ℂ)

/-- 原典の G* と G の同型。 -/
def conjugateEquiv (G : Subgroup SL(2, ℂ)) :
    G ≃* G.map conjugate.toMonoidHom :=
  G.equivMapOfInjective _ conjugate.injective

-- 行列とベクトルをともに複素共役すると、作用の結果も複素共役になる。
theorem conjugate_action (g : SL(2, ℂ)) (z : Fin 2 → ℂ) :
    (conjugate g).val *ᵥ (fun i => star (z i)) = fun i => star ((g.val *ᵥ z) i) := by
  funext i
  change ∑ j, star (g.val i j) * star (z j) = star (∑ j, g.val i j * z j)
  simp [mul_comm]

/-- 原典 p. 16 の (X,Y,Z)。 -/
def F (z : Fin 2 → ℂ) : Fin 3 → ℝ :=
  ![Complex.normSq (z 0) - Complex.normSq (z 1),
    2 * (z 0 * star (z 1)).re, -2 * (z 0 * star (z 1)).im]

-- F の値の長さの二乗は元の複素ベクトルの長さの4乗に等しい。
theorem sphere_identity (z : Fin 2 → ℂ) :
    F z 0 ^ 2 + F z 1 ^ 2 + F z 2 ^ 2 =
      (Complex.normSq (z 0) + Complex.normSq (z 1)) ^ 2 := by
  simp [F, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- 原典の g₁, g₃ に対応する対角因子。 -/
def diagRotation (t : ℝ) := diagMat (Circle.exp (-t))

/-- 位相の半和と半差を使うと、零成分があっても同じ式で分解できる。 -/
theorem factorization (A : SU 2) :
    ∃ s t u : ℝ, A.val = diagRotation s * g2 t * diagRotation u := by
  let a := A.val 0 0
  let b := A.val 0 1
  let w : ℂ := ⟨‖a‖,‖b‖⟩
  have hw : ‖w‖ = 1 := by
    have h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
      rw [Complex.sq_norm,Complex.sq_norm]
      exact (SU2_entries A).2.2
    have h' : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simpa [w,pow_two] using h
    nlinarith [norm_nonneg w]
  have hc : Real.cos w.arg = ‖a‖ := by simpa [hw] using Complex.norm_mul_cos_arg w
  have hs : Real.sin w.arg = ‖b‖ := by simpa [hw] using Complex.norm_mul_sin_arg w
  let s := -(a.arg+b.arg)/2
  let u := -(a.arg-b.arg)/2
  have ha : Complex.exp ((-s : ℝ) * Complex.I) * (‖a‖ : ℂ) *
      Complex.exp ((-u : ℝ) * Complex.I) = a := by
    rw [mul_comm _ (‖a‖ : ℂ),mul_assoc,← Complex.exp_add,← add_mul,← Complex.ofReal_add,
      show -s + -u = a.arg by unfold s u; ring]
    exact Complex.norm_mul_exp_arg_mul_I a
  have hb : Complex.exp ((-s : ℝ) * Complex.I) * (‖b‖ : ℂ) *
      (starRingEnd ℂ) (Complex.exp ((-u : ℝ) * Complex.I)) = b := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal,Complex.conj_I,mul_neg,
      ← neg_mul, ← Complex.ofReal_neg,mul_comm _ (‖b‖ : ℂ),mul_assoc,← Complex.exp_add,
      ← add_mul,← Complex.ofReal_add,show -s + - -u = b.arg by unfold s u; ring]
    exact Complex.norm_mul_exp_arg_mul_I b
  have ha' := congrArg (starRingEnd ℂ) ha
  have hb' := congrArg (starRingEnd ℂ) hb
  simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply] at ha' hb'
  refine ⟨s,w.arg,u,?_⟩
  simp only [Complex.ofReal_neg,neg_mul,Complex.exp_neg,map_inv₀] at ha hb ha' hb'
  obtain ⟨h10,h11,_⟩ := SU2_entries A
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [diagRotation,diagMat,Circle.coe_exp,g2,Matrix.mul_apply,Fin.sum_univ_two,hc,hs]
  · exact ha.symm
  · exact hb.symm
  · rw [h10]; exact congrArg Neg.neg hb'.symm
  · rw [h11]; exact ha'.symm

-- 対角行列による作用は F を通じて角度が2倍の X 軸回転に移る。
theorem diagonal_rotation (t : ℝ) (z : Fin 2 → ℂ) :
    F (diagRotation t *ᵥ z) = rotX (2*t) *ᵥ F z := by
  have h : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
    simpa [pow_two] using Real.cos_sq_add_sin_sq t
  funext i
  fin_cases i <;>
    simp [diagRotation,diagMat,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      h, F, rotX, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Real.cos_two_mul', Real.sin_two_mul] <;> try ring1
  linear_combination ((z 0).re ^ 2 + (z 0).im ^ 2 - (z 1).re ^ 2 - (z 1).im ^ 2) *
    Real.sin_sq_add_cos_sq t

-- 中間因子 g₂ の作用は F を通じて角度が2倍の Z 軸回転に移る。
theorem middle_rotation (t : ℝ) (z : Fin 2 → ℂ) :
    F (g2 t *ᵥ z) = rotZ (2*t) *ᵥ F z := by
  funext i
  fin_cases i <;>
    simp [-Complex.ofReal_cos,-Complex.ofReal_sin,g2, F, rotZ, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Real.cos_two_mul', Real.sin_two_mul] <;> try ring1
  linear_combination (-1 * ((z 0).re * (z 1).im - (z 0).im * (z 1).re)) * Real.sin_sq_add_cos_sq t

/-- 原典 pp. 16–18 の X, Z, X 軸まわりの倍角回転。 -/
theorem three_rotations (A : SU 2) :
    ∃ s t u : ℝ, A.val = diagRotation s * g2 t * diagRotation u ∧
      ∀ z, F (A.val *ᵥ z) = (rotX (2*s) * rotZ (2*t) * rotX (2*u)) *ᵥ F z := by
  obtain ⟨s,t,u,h⟩ := factorization A
  refine ⟨s,t,u,h,fun z => ?_⟩
  rw [h, ← mulVec_mulVec, ← mulVec_mulVec, diagonal_rotation, middle_rotation,
    diagonal_rotation, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- 四元数の基底 (i,j,k) では原典の座標は (X,Z,Y) の順になる。 -/
def coords (z : Fin 2 → ℂ) : Fin 3 → ℝ := ![F z 0, F z 2, F z 1]

set_option maxHeartbeats 1200000 in
/-- 3因子への分解を経ず、任意の行列について一度に計算する。 -/
theorem equivariant (A : SU 2) (z : Fin 2 → ℂ) :
    coords (A.val *ᵥ z) = (su2ToSO3 A).val *ᵥ coords z := by
  change _ = conjMatrix (SU2_to_U A.val) *ᵥ coords z
  obtain ⟨h₁, h₂⟩ := entries A.property
  rw [conjMatrix_eq]
  funext i
  fin_cases i <;>
    simp [coords, F, SU2_to_U, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
      h₁, h₂, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

end
