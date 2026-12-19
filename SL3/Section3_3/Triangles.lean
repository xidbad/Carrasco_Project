import SL3.Section3_3.HessianOrders

/-! 定義29、注意30、pp.39–44. 三角形の方程式を三次式で表す。 -/
open Matrix Subgroup
noncomputable section

-- ベクトルの三つの座標の積を定める。
def sl3Product (x : Vec3C) := x 0 * x 1 * x 2
-- 三つの座標の三乗和を定める。
def sl3Cubes (x : Vec3C) := x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3

-- 座標の積と三乗和から4個の三角形に対応する三次形式を定める。
def sl3Triangle (i : Fin 4) (x : Vec3C) : ℂ :=
  ![sl3Product x, sl3Cubes x - 3*sl3Product x,
    sl3Cubes x - 3*sl3Omega*sl3Product x,
    sl3Cubes x - 3*sl3Omega^2*sl3Product x] i

-- 各群元の作用で関数が非零の定数倍に移るという相対不変性を定める。
def sl3RelativeInvariant (G : Subgroup SL3C) (f : Vec3C → ℂ) :=
  ∀ g ∈ G, ∃ a : ℂ, a ≠ 0 ∧ ∀ x, f (g.val *ᵥ x) = a * f x

-- 生成元ごとの相対不変性を生成部分群全体に拡張する。
theorem sl3InvariantClosure {X : Set SL3C} (f : Vec3C → ℂ)
    (h : ∀ g ∈ X, ∃ a : ℂ, a ≠ 0 ∧ ∀ x, f (g.val *ᵥ x) = a * f x) :
    sl3RelativeInvariant (Subgroup.closure X) f := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => exact ⟨1,one_ne_zero,by simp⟩
  | mul g u _ _ ig iu =>
    obtain ⟨a,ha,e⟩ := ig
    obtain ⟨b,hb,k⟩ := iu
    exact ⟨a*b,mul_ne_zero ha hb,fun x => by
      rw [SpecialLinearGroup.coe_mul,← mulVec_mulVec,e,k,mul_assoc]⟩
  | inv g _ ih =>
    obtain ⟨a,ha,e⟩ := ih
    refine ⟨a⁻¹,inv_ne_zero ha,fun x => ?_⟩
    have u := e ((g⁻¹).val *ᵥ x)
    rw [mulVec_mulVec,← SpecialLinearGroup.coe_mul,mul_inv_cancel,
      SpecialLinearGroup.coe_one,one_mulVec] at u
    rw [u,inv_mul_cancel_left₀ ha]

-- 添字 1、2、3 の三次形式をそれぞれ ω を用いた三つの一次形式の積に分解する。
theorem sl3TriangleFactors (x : Vec3C) :
    sl3Triangle 1 x = (x 0+x 1+x 2)*(x 0+sl3Omega*x 1+sl3Omega^2*x 2)*
        (x 0+sl3Omega^2*x 1+sl3Omega*x 2) ∧
    sl3Triangle 2 x = (x 0+x 1+sl3Omega*x 2)*(x 0+sl3Omega*x 1+x 2)*
        (x 0+sl3Omega^2*x 1+sl3Omega^2*x 2) ∧
    sl3Triangle 3 x = (x 0+x 1+sl3Omega^2*x 2)*(x 0+sl3Omega*x 1+sl3Omega*x 2)*
        (x 0+sl3Omega^2*x 1+x 2) := by
  simp [sl3Triangle,sl3Cubes,sl3Product]
  grind [sl3Omega_sum,sl3Omega_cube]

-- 4個の三角形に対応する各三次形式は D′ の相対不変式である。
theorem sl3FourTriangles (i : Fin 4) : sl3RelativeInvariant sl3D' (sl3Triangle i) := by
  apply sl3InvariantClosure
  simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
  refine ⟨⟨1,one_ne_zero,?_⟩,⟨1,one_ne_zero,?_⟩,⟨-1,by norm_num,?_⟩⟩
  all_goals
    intro x
    fin_cases i <;>
      simp [sl3Triangle,sl3Cubes,sl3Product,sl3S,sl3T,sl3MinusSwap,sl3Q,
        Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> grind [sl3Omega_cube]

/-- p.42. V による引き戻しは (12)(34)。 -/
theorem sl3TriangleV (x : Vec3C) :
    sl3Triangle 0 (sl3V.val *ᵥ x) = sl3Den⁻¹^3 * sl3Triangle 1 x ∧
    sl3Triangle 1 (sl3V.val *ᵥ x) = 27*sl3Den⁻¹^3 * sl3Triangle 0 x ∧
    sl3Triangle 2 (sl3V.val *ᵥ x) = (3-3*sl3Omega)*sl3Den⁻¹^3 * sl3Triangle 3 x ∧
    sl3Triangle 3 (sl3V.val *ᵥ x) = (3-3*sl3Omega^2)*sl3Den⁻¹^3 * sl3Triangle 2 x := by
  have p : sl3Product (sl3Fourier *ᵥ x) = sl3Triangle 1 x := by
    rw [(sl3TriangleFactors x).1]
    simp [sl3Product,sl3Fourier,mulVec,dotProduct,Fin.sum_univ_succ,add_assoc]
  have c : sl3Cubes (sl3Fourier *ᵥ x) = 3*(sl3Cubes x+6*sl3Product x) := by
    simp [sl3Cubes,sl3Product,sl3Fourier,mulVec,dotProduct,Fin.sum_univ_succ]
    grind [sl3Omega_sum,sl3Omega_cube]
  have pm : sl3Product (sl3V.val *ᵥ x) = sl3Den⁻¹^3 * sl3Triangle 1 x := by
    rw [← p]
    simp only [sl3V,smul_mulVec,sl3Product,Pi.smul_apply,smul_eq_mul]
    ring
  have cm : sl3Cubes (sl3V.val *ᵥ x) = sl3Den⁻¹^3 * (3*(sl3Cubes x+6*sl3Product x)) := by
    rw [← c]
    simp only [sl3V,smul_mulVec,sl3Cubes,Pi.smul_apply,smul_eq_mul]
    ring
  simp [sl3Triangle,pm,cm] at *
  grind [sl3Omega_sum,sl3Omega_cube]

/-- p.44. U による引き戻しは (234)。 -/
theorem sl3TriangleU (x : Vec3C) :
    sl3Triangle 0 (sl3U.val *ᵥ x) = sl3Triangle 0 x ∧
    sl3Triangle 1 (sl3U.val *ᵥ x) = sl3Omega^2 * sl3Triangle 2 x ∧
    sl3Triangle 2 (sl3U.val *ᵥ x) = sl3Omega^2 * sl3Triangle 3 x ∧
    sl3Triangle 3 (sl3U.val *ᵥ x) = sl3Omega^2 * sl3Triangle 1 x := by
  simp [sl3Triangle,sl3Cubes,sl3Product,sl3U,mulVec,dotProduct,Fin.sum_univ_succ]
  grind [sl3Omega_cube,sl3Epsilon_cube]

/-- pp.43–44. UVU⁻¹ による引き戻しは (14)(23)。 -/
theorem sl3TriangleP (x : Vec3C) :
    (sl3Triangle 0 (sl3P.val *ᵥ x) = 0 ↔ sl3Triangle 3 x = 0) ∧
    (sl3Triangle 1 (sl3P.val *ᵥ x) = 0 ↔ sl3Triangle 2 x = 0) ∧
    (sl3Triangle 2 (sl3P.val *ᵥ x) = 0 ↔ sl3Triangle 1 x = 0) ∧
    (sl3Triangle 3 (sl3P.val *ᵥ x) = 0 ↔ sl3Triangle 0 x = 0) := by
  let y := (sl3U⁻¹).val *ᵥ x
  have e : sl3U.val *ᵥ y = x := by
    unfold y; rw [mulVec_mulVec,← SpecialLinearGroup.coe_mul,mul_inv_cancel]; simp
  have p : sl3P.val *ᵥ x = sl3U.val *ᵥ (sl3V.val *ᵥ y) := by
    unfold sl3P y
    rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,← mulVec_mulVec,← mulVec_mulVec]
  obtain ⟨u0,u1,u2,u3⟩ := sl3TriangleU y
  rw [e] at u0 u1 u2 u3
  obtain ⟨w0,w1,w2,w3⟩ := sl3TriangleU (sl3V.val *ᵥ y)
  obtain ⟨v0,v1,v2,v3⟩ := sl3TriangleV y
  have ne : sl3Omega ≠ 0 := fun h => by have := sl3Omega_cube; simp [h] at this
  have n1 : 3-3*sl3Omega ≠ 0 := by grind [sl3Omega_sum]
  have n2 : 3-3*sl3Omega^2 ≠ 0 := by grind [sl3Omega_sum]
  simp [-mulVec_mulVec,p,u0,u1,u2,u3,w0,w1,w2,w3,v0,v1,v2,v3,ne,n1,n2,sl3Den_ne]

end
