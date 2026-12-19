import Mathlib.Analysis.Complex.Circle
import SL2.«Section2.1».DoubleCover

/-! # §§2.2–2.3　単位円から対角行列、単位四元数、回転行列への写像 -/

open Matrix Complex Real MatrixGroups SpecialLinearGroup

noncomputable section

/-- The rotation about the `X`-axis through the angle `θ`. -/
def rotX (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ]

/-- The rotation about the `Z`-axis, written as in Step 2 (the matrix `g₂`). -/
def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, Real.sin θ, 0; -Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- The matrix `g₂ ∈ SU(2)` of Step 2. -/
def g2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), Real.sin θ; -Real.sin θ, Real.cos θ]

/-- The matrix of a rotation about the `X`-axis given by a point `z` of the unit circle. -/
def rotXMat (z : Circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, (z : ℂ).re, -(z : ℂ).im; 0, (z : ℂ).im, (z : ℂ).re]

lemma circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  nlinarith [this]

lemma rotXMat_mem (z : Circle) : rotXMat z ∈ SO 3 := by
  have h := circle_re_sq_add_im_sq z
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotXMat, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [h]
  · simp [rotXMat, Matrix.det_fin_three]; nlinarith [h]

/-- Rotations about the `X`-axis as a group homomorphism from the circle to `SO(3)`. -/
def rotHom : Circle →* SO 3 where
  toFun z := ⟨rotXMat z, rotXMat_mem z⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotXMat]
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotXMat, Circle.coe_mul] <;> ring

lemma rotHom_injective : Function.Injective rotHom := by
  intro z w h
  have h1 := congrArg (fun g : SO 3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 1 1) h
  have h2 := congrArg (fun g : SO 3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 2 1) h
  simp [rotHom, rotXMat] at h1 h2
  exact Circle.ext (Complex.ext h1 h2)

lemma rotXMat_exp (θ : ℝ) : rotXMat (Circle.exp θ) = rotX θ := by
  simp [rotXMat, rotX, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The diagonal matrix `diag(z, z̄)` in `SU(2)`. -/
def diagMat (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z : ℂ), 0; 0, (starRingEnd ℂ) (z : ℂ)]

lemma diagMat_mem (z : Circle) : diagMat z ∈ SU 2 := by
  have h := Circle.normSq_coe z
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Complex.mul_conj, h]
  · simp [diagMat, Matrix.det_fin_two, Complex.mul_conj, h]

/-- `z ↦ diag(z, z̄)` as a group homomorphism from the circle to `SU(2)`. -/
def diagHom : Circle →* SU 2 where
  toFun z := ⟨diagMat z, diagMat_mem z⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagMat]
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagMat, Circle.coe_mul]

lemma diagHom_injective : Function.Injective diagHom := by
  intro z w h
  exact Circle.ext (congrArg (fun g : SU 2 => g.val 0 0) h)

lemma diagMat_eq_inv (z : Circle) : diagMat z = !![(z : ℂ), 0; 0, (z : ℂ)⁻¹] := by
  rw [diagMat, ← Circle.coe_inv_eq_conj, Circle.coe_inv]

/-- The quaternion `re z + (im z) i`. -/
def quatOf (z : Circle) : Quaternion ℝ := ⟨(z : ℂ).re, (z : ℂ).im, 0, 0⟩

lemma quatOf_mem (z : Circle) : quatOf z ∈ U := SU2_mem_U (diagHom z)

/-- The unit quaternion corresponding to a diagonal matrix. -/
def quatHom : Circle →* U := SU2_equiv_U.toMonoidHom.comp diagHom

/-! ### The coordinates from Proposition 13 and the cover from Theorem 15 -/

lemma SU2_entries (A : SU 2) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -(starRingEnd ℂ) ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1) ∧
    (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (starRingEnd ℂ) ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
    normSq ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) + normSq ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
      = 1 := by
  obtain ⟨h₁, h₂⟩ := SU2_form A
  refine ⟨h₁, h₂, ?_⟩
  simp only [Complex.normSq_apply]
  nlinarith [SU2_norm A]

abbrev quatOfMat := SU2_to_U
abbrev matOfQuat := U_to_SU2

lemma normSq_entries (A : SU 2) :
    ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re ^ 2 + ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im ^ 2 +
    ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re ^ 2 + ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im ^ 2
      = 1 := SU2_norm A

lemma quatOfMat_mem (A : SU 2) : quatOfMat A ∈ U := SU2_mem_U A

lemma U_normSq (q : U) :
    (q : Quaternion ℝ).re ^ 2 + (q : Quaternion ℝ).imI ^ 2 + (q : Quaternion ℝ).imJ ^ 2 +
      (q : Quaternion ℝ).imK ^ 2 = 1 := isUnitQ_of_mem_U q

lemma matOfQuat_mem (q : U) : matOfQuat q ∈ SU 2 := U_mem_SU2 q

lemma quatOfMat_mul (A B : SU 2) :
    quatOfMat ((A * B : SU 2) : Matrix (Fin 2) (Fin 2) ℂ) = quatOfMat A * quatOfMat B :=
  toQuat_mul B.2

abbrev SU2EquivU := SU2_equiv_U

lemma SU2EquivU_apply (A : SU 2) :
    (SU2EquivU A : Quaternion ℝ) =
      ⟨((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re, ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im,
        ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re, ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im⟩ :=
  rfl

lemma SU2EquivU_diagHom (z : Circle) : SU2EquivU (diagHom z) = quatHom z := rfl

abbrev rotMatOfQuat := conjMatrix

lemma rotMatOfQuat_mem' (q : Quaternion ℝ) (hq : IsUnitQ q) : rotMatOfQuat q ∈ SO 3 :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (conjMatrix_mul_transpose hq), conjMatrix_det hq⟩

lemma rotMatOfQuat_mem (q : U) : rotMatOfQuat q ∈ SO 3 := (hMat q).2

lemma rotMatOfQuat_mul (p q : Quaternion ℝ) :
    rotMatOfQuat (p * q) = rotMatOfQuat p * rotMatOfQuat q := conjMatrix_mul p q

abbrev quatToRot := hMat

lemma quatToRot_eq_one_iff (q : U) : quatToRot q = 1 ↔ q = 1 ∨ q = -1 := by
  change q ∈ hMat.ker ↔ _
  rw [hMat_ker, mem_plusminusone]
  rfl

lemma quatToRot_quatHom (z : Circle) : quatToRot (quatHom z) = rotHom (z ^ 2) := by
  have h := circle_re_sq_add_im_sq z
  apply Subtype.ext
  change conjMatrix (quatOf z) = rotXMat (z ^ 2)
  rw [conjMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatOf, rotXMat, pow_two, Circle.coe_mul] <;> nlinarith [h]

abbrev coverMap := su2ToSO3

theorem coverMap_eq_one_iff (A : SU 2) :
    coverMap A = 1 ↔
      (A : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (A : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  change A ∈ su2ToSO3.ker ↔ _
  rw [su2ToSO3_ker, mem_plusminusI]
  exact or_congr (Subtype.ext_iff (a1 := A) (a2 := 1))
    (Subtype.ext_iff (a1 := A) (a2 := minusI))

lemma coverMap_diagHom (z : Circle) : coverMap (diagHom z) = rotHom (z ^ 2) :=
  quatToRot_quatHom z

end
