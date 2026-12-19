import Mathlib.Analysis.Complex.Circle
import SL2.Section2_1.DoubleCover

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

-- 単位円上の複素数では実部と虚部の平方和が 1 になる。
lemma circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  nlinarith [this]

-- 単位円の元から作った X 軸回転行列が SO(3) に属することを示す。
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

-- X 軸回転の行列から元の単位複素数が一意に決まる。
lemma rotHom_injective : Function.Injective rotHom := by
  intro z w h
  have h1 := congrArg (fun g : SO 3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 1 1) h
  have h2 := congrArg (fun g : SO 3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 2 1) h
  simp [rotHom, rotXMat] at h1 h2
  exact Circle.ext (Complex.ext h1 h2)

-- 偏角 θ の単位複素数を使うと角 θ の X 軸回転が得られる。
lemma rotXMat_exp (θ : ℝ) : rotXMat (Circle.exp θ) = rotX θ := by
  simp [rotXMat, rotX, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The diagonal matrix `diag(z, z̄)` in `SU(2)`. -/
def diagMat (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z : ℂ), 0; 0, (starRingEnd ℂ) (z : ℂ)]

-- 単位複素数とその共役を対角に並べた行列は SU(2) に属する。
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

-- 単位円から SU(2) の対角部分群への準同型は単射である。
lemma diagHom_injective : Function.Injective diagHom := by
  intro z w h
  exact Circle.ext (congrArg (fun g : SU 2 => g.val 0 0) h)

-- 単位複素数の共役を逆元で書き、対角成分を z と z⁻¹ で表す。
lemma diagMat_eq_inv (z : Circle) : diagMat z = !![(z : ℂ), 0; 0, (z : ℂ)⁻¹] := by
  rw [diagMat, ← Circle.coe_inv_eq_conj, Circle.coe_inv]

/-- The quaternion `re z + (im z) i`. -/
def quatOf (z : Circle) : Quaternion ℝ := ⟨(z : ℂ).re, (z : ℂ).im, 0, 0⟩

-- 単位円の点を実部と i 成分に入れた四元数は単位四元数になる。
lemma quatOf_mem (z : Circle) : quatOf z ∈ U := SU2_mem_U (diagHom z)

/-- The unit quaternion corresponding to a diagonal matrix. -/
def quatHom : Circle →* U := SU2_equiv_U.toMonoidHom.comp diagHom

/-! ### The coordinates from Proposition 13 and the cover from Theorem 15 -/

-- SU(2) の第2行を第1行の共役で表し、第1行の長さが 1 であることを示す。
lemma SU2_entries (A : SU 2) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -(starRingEnd ℂ) ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1) ∧
    (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (starRingEnd ℂ) ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
    normSq ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) + normSq ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
      = 1 := by
  obtain ⟨h₁, h₂⟩ := SU2_form A
  refine ⟨h₁, h₂, ?_⟩
  simp only [Complex.normSq_apply]
  nlinarith [SU2_norm A]

-- SU(2) の行列の第1行から四元数の4成分を取り出す。
abbrev quatOfMat := SU2_to_U
-- 単位四元数の4成分から対応する複素行列を作る。
abbrev matOfQuat := U_to_SU2

-- SU(2) の第1行の実部・虚部を合わせた4成分の平方和は 1 である。
lemma normSq_entries (A : SU 2) :
    ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re ^ 2 + ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im ^ 2 +
    ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re ^ 2 + ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im ^ 2
      = 1 := SU2_norm A

-- SU(2) の行列から得られる四元数が単位四元数群に属することを示す。
lemma quatOfMat_mem (A : SU 2) : quatOfMat A ∈ U := SU2_mem_U A

-- 単位四元数のノルムの二乗が 1 であることを成分で表す。
lemma U_normSq (q : U) :
    (q : Quaternion ℝ).re ^ 2 + (q : Quaternion ℝ).imI ^ 2 + (q : Quaternion ℝ).imJ ^ 2 +
      (q : Quaternion ℝ).imK ^ 2 = 1 := isUnitQ_of_mem_U q

-- 単位四元数に対応する行列が SU(2) に属することを示す。
lemma matOfQuat_mem (q : U) : matOfQuat q ∈ SU 2 := U_mem_SU2 q

-- 行列の積に対応する四元数は各行列に対応する四元数の積である。
lemma quatOfMat_mul (A B : SU 2) :
    quatOfMat ((A * B : SU 2) : Matrix (Fin 2) (Fin 2) ℂ) = quatOfMat A * quatOfMat B :=
  toQuat_mul B.2

-- SU(2) と単位四元数群の群同型を定める。
abbrev SU2EquivU := SU2_equiv_U

-- 群同型の値を行列から計算した四元数で表す。
lemma SU2EquivU_apply (A : SU 2) :
    (SU2EquivU A : Quaternion ℝ) =
      ⟨((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re, ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im,
        ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re, ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im⟩ :=
  rfl

-- 対角行列の像は同じ単位複素数から作った四元数に等しい。
lemma SU2EquivU_diagHom (z : Circle) : SU2EquivU (diagHom z) = quatHom z := rfl

-- 四元数の共役作用を表す3次行列を定める。
abbrev rotMatOfQuat := conjMatrix

-- ノルムが 1 の四元数から得られる行列は SO(3) に属する。
lemma rotMatOfQuat_mem' (q : Quaternion ℝ) (hq : IsUnitQ q) : rotMatOfQuat q ∈ SO 3 :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (conjMatrix_mul_transpose hq), conjMatrix_det hq⟩

-- 単位四元数群の元に対応する回転行列は SO(3) に属する。
lemma rotMatOfQuat_mem (q : U) : rotMatOfQuat q ∈ SO 3 := (hMat q).2

-- 四元数の積は対応する行列の積に移る。
lemma rotMatOfQuat_mul (p q : Quaternion ℝ) :
    rotMatOfQuat (p * q) = rotMatOfQuat p * rotMatOfQuat q := conjMatrix_mul p q

-- 単位四元数群から SO(3) への回転の準同型を表す。
abbrev quatToRot := hMat

-- 恒等回転を与える単位四元数は 1 と −1 に限る。
lemma quatToRot_eq_one_iff (q : U) : quatToRot q = 1 ↔ q = 1 ∨ q = -1 := by
  change q ∈ hMat.ker ↔ _
  rw [hMat_ker, mem_plusminusone]
  rfl

-- 単位複素数に対応する四元数の回転は、その複素数の二乗で表される。
lemma quatToRot_quatHom (z : Circle) : quatToRot (quatHom z) = rotHom (z ^ 2) := by
  have h := circle_re_sq_add_im_sq z
  apply Subtype.ext
  change conjMatrix (quatOf z) = rotXMat (z ^ 2)
  rw [conjMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatOf, rotXMat, pow_two, Circle.coe_mul] <;> nlinarith [h]

-- SU(2) から単位四元数群を経て SO(3) に至る被覆写像を表す。
abbrev coverMap := su2ToSO3

-- 被覆写像の下で恒等回転に移る行列を ±I₂ と特徴づける。
theorem coverMap_eq_one_iff (A : SU 2) :
    coverMap A = 1 ↔
      (A : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (A : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  change A ∈ su2ToSO3.ker ↔ _
  rw [su2ToSO3_ker, mem_plusminusI]
  exact or_congr (Subtype.ext_iff (a1 := A) (a2 := 1))
    (Subtype.ext_iff (a1 := A) (a2 := minusI))

-- 対角行列を被覆写像で移すと単位複素数の二乗に対応する回転になる。
lemma coverMap_diagHom (z : Circle) : coverMap (diagHom z) = rotHom (z ^ 2) :=
  quatToRot_quatHom z

end
