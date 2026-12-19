import SL2.Section2_1.SU2Basic

/-! # 命題13（pp. 11–12）

`SU(2)` と3次元球面の全単射、および単位四元数群との群同型。
-/

open Matrix Quaternion

noncomputable section

-- 3次元球面 : {(x₁, x₂, x₃, x₄) ∈ ℝ⁴ | x₁² + x₂² + x₃² + x₄² = 1}
abbrev S₃ := {x : Fin 4 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 = 1}

/- `SU 2 ↦ S₃` -/
/- SU 2 = {!![a, b; -star b, star a] | a, b ∈ ℂ, |a|² + |b|² = 1}
    a = u₁ + iv₁, b = u₂ + iv₂ → u₁² + v₁² + u₂² + v₂² = 1
    → (u₁, v₁, u₂, v₂) ∈ S₃ -/
def SU2_to_S₃ (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ
  | 0 => (M 0 0).re  -- x 0 = u₁
  | 1 => (M 0 0).im  -- x 1 = v₁
  | 2 => (M 0 1).re  -- x 2 = u₂
  | 3 => (M 0 1).im  -- x 3 = v₂

/- u₁² + v₁² + u₂² + v₂² = 1 -/
lemma SU2_norm (M : SU 2) : (M.val 0 0).re ^ 2 + (M.val 0 0).im ^ 2 +
    (M.val 0 1).re ^ 2 + (M.val 0 1).im ^ 2 = 1 := by
  obtain ⟨h₁, h₂⟩ := M.2                    -- .2 ↔ .property (.1 ↔ .val)
  have := congr_fun (congr_fun h₁.2 0) 0    -- h₁.2 の両辺の 0 0 成分
  simp [Matrix.mul_apply, Complex.ext_iff] at this -- 行列の積の成分, 実部•虚部
  linarith

-- SU(2) の元から3次元球面 S³ の点への写像を定める。
def SU2_to_S₃' (M : SU 2) : S₃ := ⟨SU2_to_S₃ M, SU2_norm M⟩


/- `S₃ ↦ SU 2` -/
def S₃_to_SU2 (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨x 0, x 1⟩, ⟨x 2, x 3⟩; ⟨-x 2, x 3⟩, ⟨x 0, -x 1⟩]

-- S³ の点から作った行列が SU(2) に属することを示す。
lemma S₃_mem_SU2 (x : S₃) : S₃_to_SU2 x ∈ SU 2 := by
  constructor
  · apply mem_unitaryGroup_iff.mpr
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, S₃_to_SU2, Complex.ext_iff, Complex.mul_conj]
    <;> ring_nf <;> norm_num <;> linarith [x.2.symm]
  · simp [det_fin_two, S₃_to_SU2, Complex.ext_iff]
    ring_nf; norm_num
    exact x.2

-- S³ の点に対応する SU(2) の元を返す写像を定める。
def S₃_to_SU2' (x : S₃) : SU 2 := ⟨S₃_to_SU2 x, S₃_mem_SU2 x⟩

-- SU(2) から S³ を経て行列に戻すと元の行列になる。
lemma SU2_left_inv_S₃ (M : SU 2) : S₃_to_SU2' (SU2_to_S₃' M) = M := by
  ext i j; fin_cases i <;> fin_cases j
  <;> simp [S₃_to_SU2', SU2_to_S₃', SU2_form, S₃_to_SU2, SU2_to_S₃]

-- S³ から SU(2) を経て球面に戻すと元の点になる。
lemma SU2_right_inv_S₃ (x : S₃) : SU2_to_S₃' (S₃_to_SU2' x) = x := by
  ext i; fin_cases i <;> simp [SU2_to_S₃', S₃_to_SU2', S₃_to_SU2, SU2_to_S₃]

-- SU(2) と3次元球面 S³ の間の全単射を定める。
def SU2_equiv_S₃ : SU 2 ≃ S₃ where
  toFun := SU2_to_S₃'
  invFun := S₃_to_SU2'
  left_inv := SU2_left_inv_S₃
  right_inv := SU2_right_inv_S₃


/- `SU 2 ↦ U` -/
/-  !![a, b; -star b, star a] ∈ SU 2 ↦ a + bj ∈ U
    a = u₁ + iv₁, b = u₂ + iv₂ → u₁² + v₁² + u₂² + v₂² = 1
    !![u₁ + iv₁, u₂ + iv₂; -u₂ + iv₂, u₁ - iv₁] ∈ SU 2 ↦ (u₁ + iv₁) + (u₂ + iv₂)j
    = u₁ + iv₁ + ju₂ + kv₂ ∈ U, (∵ ij = k, u₁² + u₂² + v₁² + v₂² = 1) -/
def SU2_to_U (M : Matrix (Fin 2) (Fin 2) ℂ) : ℍ[ℝ] :=
  ⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im⟩  -- u₁ + iv₁ + ju₂ + kv₂

-- SU(2) の第1行から得た四元数が単位四元数群に属することを示す。
lemma SU2_mem_U (M : SU 2) : SU2_to_U M.val ∈ U := by
  have h : Quaternion.normSq (SU2_to_U M.val) = 1 := by
    simpa only [Quaternion.normSq_def', SU2_to_U] using SU2_norm M
  constructor <;> simp [Quaternion.star_mul_self, Quaternion.self_mul_star, h]


-- SU(2) の元を単位四元数に移す写像を定める。
def SU2_to_U' (M : SU 2) : U := ⟨SU2_to_U M.val, SU2_mem_U M⟩


/- `U ↦ SU 2` -/
/- u₁ + iv₁ + ju₂ + kv₂ = (u₁ + iv₁) + (u₂ + iv₂)j ∈ U ↦ !![u₁ + iv₁, u₂ + iv₂; -u₂ + iv₂, u₁ - iv₁] ∈ SU 2
    u₁² + v₁² + u₂² + v₂² = 1 → a = u₁ + iv₁, b = u₂ + iv₂, !![a, b; -star b, star a] ∈ SU 2 -/
def U_to_SU2 (q : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]


-- 単位四元数から作った行列が SU(2) に属することを示す。
lemma U_mem_SU2 (q : U) : U_to_SU2 q.val ∈ SU 2 := by
  have h_norm : q.val.re^2 + q.val.imI^2 + q.val.imJ^2 + q.val.imK^2 = 1 := by
    have h := congr_arg (fun x : ℍ[ℝ] => x.re) q.2.2
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_one] at h
    linarith [h]
  constructor <;> simp [U_to_SU2]
  · apply mem_unitaryGroup_iff.mpr
    simp [← ext_iff, Fin.forall_fin_two]
    simp [vecMul, dotProduct, Complex.ext_iff]
    ring_nf; norm_num; exact h_norm
  · simp [Complex.ext_iff]
    constructor <;> linarith [h_norm]


-- 単位四元数に対応する SU(2) の元を返す写像を定める。
def U_to_SU2' (q : U) : SU 2 := ⟨U_to_SU2 q.val, U_mem_SU2 q⟩


-- 行列を単位四元数に変換してから行列に戻すと元の行列になる。
lemma SU2_left_inv_U (M : SU 2) : U_to_SU2' (SU2_to_U' M) = M := by
  ext i j; fin_cases i <;> fin_cases j
  <;> simp [U_to_SU2', SU2_to_U', SU2_form, U_to_SU2, SU2_to_U]


-- 単位四元数を行列に変換してから四元数に戻すと元の四元数になる。
lemma SU2_right_inv_U (q : U) : SU2_to_U' (U_to_SU2' q) = q := by
  simp [U_to_SU2', SU2_to_U', U_to_SU2, SU2_to_U]

-- 準同型
lemma SU2_map_mul_U (M N : SU 2) : SU2_to_U' (M * N) = SU2_to_U' M * SU2_to_U' N := by
  apply Subtype.ext
  apply Quaternion.ext_iff.mpr
  simp [SU2_to_U', SU2_to_U, Matrix.mul_apply, Fin.sum_univ_two]
  have hM := SU2_form M
  have hN := SU2_form N
  simp_all [Complex.ext_iff]
  exact ⟨by ring, by ring, by ring, by ring⟩


-- SU(2) と単位四元数群の間の乗法を保つ全単射を定める。
def SU2_equiv_U : SU 2 ≃* U where  -- 積の構造を保つ
  toFun := SU2_to_U'
  invFun := U_to_SU2'
  left_inv := SU2_left_inv_U
  right_inv := SU2_right_inv_U
  map_mul' := SU2_map_mul_U

end
