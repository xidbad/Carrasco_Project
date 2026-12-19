import SL2.«Section2.1».ConjugationMatrix
import SL2.«Section2.1».AxisAngle

/-! # §2.1 定理15（pp. 12–14）単位四元数から SO(3) への全射準同型 -/

open Quaternion Matrix

noncomputable section

-- -1 ∈ U
def minusone : U := ⟨-1, by constructor <;> simp⟩

-- plusminusone = {-1, 1} ⊆ U
def plusminusone : Subgroup U := Subgroup.closure {minusone}

/-- 単位四元数の座標表示 -/
lemma isUnitQ_of_mem_U (q : U) : IsUnitQ q.val := by
  have := unitQuaternion_coordinate_equation q
  show q.val.re ^ 2 + q.val.imI ^ 2 + q.val.imJ ^ 2 + q.val.imK ^ 2 = 1
  linarith

/-- ノルムが 1 の四元数は単位四元数 -/
lemma mem_U_of_normSq {q : ℍ[ℝ]} (h : Quaternion.normSq q = 1) : q ∈ U := by
  constructor
  · rw [Quaternion.star_mul_self, h]; norm_num
  · rw [Quaternion.self_mul_star, h]; norm_num


/-- `q ↦ (x ↦ q x q⁻¹)` の行列表示. これが求める準同型 `h : U →* SO 3` -/
def hMat : U →* SO 3 where
  toFun q := ⟨conjMatrix q.val, by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    exact ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (conjMatrix_mul_transpose (isUnitQ_of_mem_U q)),
      conjMatrix_det (isUnitQ_of_mem_U q)⟩⟩
  map_one' := by ext i j; simp [conjMatrix_one]
  map_mul' p q := by ext i j; simp [conjMatrix_mul]

/-- `hMat q` は `r_q q` (純虚四元数 ≅ ℝ³ 上の共役作用) の行列表示になっている -/
lemma hMat_apply_eq_conj (q : U) (x : ℍ[ℝ]) (hx : x.re = 0) :
    (hMat q).val *ᵥ toVec x = toVec (r_q q x) :=
  conjMatrix_mulVec_toVec q.val x hx

/- r_q q x = q * x * star q : ℍ[ℝ] → conjLin q v = toVec (r_q q ofVec v) : (Fin 3 → ℝ)
  → conjMatrix q = LinearMap.toMatrix' (conjLin q) = hMat : Matrix (Fin 3) (Fin 3) ℝ -/

-- hMat は全射
lemma hMat_surjective : Function.Surjective hMat := by
  intro R  -- R ∈ SO 3
  have hR : R.valᵀ * R.val = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.specialUnitaryGroup_le_unitaryGroup R.2)
  have hdet : R.val.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp R.2).2
  obtain ⟨q, hq, hqR⟩ := exists_conjMatrix hR hdet  -- SO 3 の任意の元はあるqで表せる
  refine ⟨⟨q, mem_U_of_normSq ((isUnitQ_iff_normSq q).mp hq)⟩, ?_⟩  -- a = q (∈ U) を代入
  exact Subtype.ext hqR

/-- `-1` で生成される部分群は `{1, -1}` -/
lemma minusone_mul_minusone : minusone * minusone = 1 := by
  apply Subtype.ext
  show (-1 : ℍ[ℝ]) * (-1 : ℍ[ℝ]) = 1
  norm_num

-- -1 ∈ U, (-1)⁻¹ = -1
lemma minusone_inv : minusone⁻¹ = minusone := inv_eq_of_mul_eq_one_right minusone_mul_minusone

-- q ∈ Subgroup.closure {minusone} ↔ q = 1 ∨ q = -1
lemma mem_plusminusone (q : U) : q ∈ plusminusone ↔ q = 1 ∨ q = minusone := by
  constructor
  · intro hq
    induction hq using Subgroup.closure_induction with  -- 閉包(最小の閉集合)の帰納法
    | mem x hx => exact Or.inr hx  -- 生成元(= -1)は命題を満たしているか
    | one => exact Or.inl rfl      -- 単位元(= 1)の場合
    | mul x y _ _ ihx ihy =>       -- 演算に関して閉じていること
      rcases ihx with rfl | rfl <;> rcases ihy with rfl | rfl <;>
      simp [minusone_mul_minusone]
    | inv x _ ihx =>               -- 逆元も命題を満たすか
      rcases ihx with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr minusone_inv
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.subset_closure rfl

/-- `hMat` の核は `{1, -1}` -/
lemma hMat_ker : hMat.ker = plusminusone := by
  ext q; rw [MonoidHom.mem_ker, mem_plusminusone]
  constructor
  · intro hq
    have h1 : conjMatrix q.val = 1 := congrArg Subtype.val hq
    rcases (conjMatrix_eq_one_iff (isUnitQ_of_mem_U q)).mp h1 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl | rfl)
    · exact map_one hMat
    · apply Subtype.ext
      show conjMatrix (-1 : ℍ[ℝ]) = 1
      rw [conjMatrix_neg, conjMatrix_one]

-- h : U →* SO 3 の全射準同型, ker h = {-1, 1} となる写像が存在する
lemma pre15 : ∃ h : U →* SO 3, Function.Surjective h ∧ h.ker = plusminusone :=
  ⟨hMat, hMat_surjective, hMat_ker⟩

end
