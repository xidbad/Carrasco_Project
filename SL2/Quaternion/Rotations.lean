import SL2.Common
import Mathlib.Analysis.Quaternion

/-! 原典の定義14・定理15（pp. 12–14）。単位四元数の共役作用から三次元の回転を構成する。 -/

open Quaternion Matrix

noncomputable section

-- v ∈ ℝ³ に対応する純虚四元数 0 + v 0 i + v 1 j + v 2 k ∈ ℍ[ℝ] を作る
def ofVec (v : Fin 3 → ℝ) : ℍ[ℝ] := ⟨0, v 0, v 1, v 2⟩

-- x ∈ ℍ[ℝ] の虚部を取り出して, 3次元ベクトルへ変換
def toVec (x : ℍ[ℝ]) : Fin 3 → ℝ := ![x.imI, x.imJ, x.imK]

-- simp で書き換えられるように
-- ofVec と toVec が互いに逆変換であること
@[simp] lemma toVec_zero (x : ℍ[ℝ]) : toVec x 0 = x.imI := rfl
@[simp] lemma toVec_one (x : ℍ[ℝ]) : toVec x 1 = x.imJ := rfl
@[simp] lemma toVec_two (x : ℍ[ℝ]) : toVec x 2 = x.imK := rfl

@[simp] lemma toVec_ofVec (v : Fin 3 → ℝ) : toVec (ofVec v) = v := by
  funext i; fin_cases i <;> rfl

@[simp] lemma ofVec_re (v : Fin 3 → ℝ) : (ofVec v).re = 0 := rfl

-- x ∈ ℍ[ℝ] の実部が0であれば, 成り立つ
lemma ofVec_toVec {x : ℍ[ℝ]} (hx : x.re = 0) : ofVec (toVec x) = x := by
  apply Quaternion.ext <;> simp [ofVec, hx]

-- q による共役作用は純虚四元数を保つ
lemma conj_re (q x : ℍ[ℝ]) (hx : x.re = 0) : (q * x * star q).re = 0 := by
  simp [hx]; ring

-- 純虚四元数に対する共役作用 `x ↦ q * x * star q` に対応する `ℝ³` 上の線形写像
-- ofVec v ∈ ℍ[ℝ] に共役作用させて, 再び toVec で ℝ³ に戻す　→ 線形写像であること
def conjLin (q : ℍ[ℝ]) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := toVec (q * ofVec v * star q)
  map_add' v w := by  -- 加法性を保つ
    have : ofVec (v + w) = ofVec v + ofVec w := by apply Quaternion.ext <;> simp [ofVec]
    funext i  -- 3 つの成分があるため, それぞれ比較
    fin_cases i <;> simp [this, mul_add, add_mul, toVec]
  map_smul' c v := by  -- スカラー倍を保つ
    have : ofVec (c • v) = c • ofVec v := by apply Quaternion.ext <;> simp [ofVec]
    funext i; fin_cases i <;> simp [this, toVec]

@[simp] lemma conjLin_apply (q : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    conjLin q v = toVec (q * ofVec v * star q) := rfl

-- `i, j, k` を基底とするq による共役作用の行列表示
/- q = q₀ + q₁i + q₂j + q₃k, v = (v₁, v₂, v₃) とすると,
r_q q (ofVec v) = 0 + {(q₀² + q₁² - q₂² - q₃²)v₁ + 2(q₁q₂ - q₀q₃)v₂ + 2(q₁q₃ + q₀q₂)v₃}i
                    + {2(q₁q₂ + q₀q₃)v₁ + (q₀² - q₁² + q₂² - q₃²)v₂ + 2(q₂q₃ - q₀q₁)v₃}j
                    + {2(q₁q₃ - q₀q₂)v₁ + 2(q₂q₃ + q₀q₁)v₂ + (q₀² - q₁² - q₂² + q₃²)v₃}k : ℍ[ℝ]

conjLin q v = ((q₀² + q₁² - q₂² - q₃²)v₁ + 2(q₁q₂ - q₀q₃)v₂ + 2(q₁q₃ + q₀q₂)v₃,
                2(q₁q₂ + q₀q₃)v₁ + (q₀² - q₁² + q₂² - q₃²)v₂ + 2(q₂q₃ - q₀q₁)v₃,
                2(q₁q₃ - q₀q₂)v₁ + 2(q₂q₃ + q₀q₁)v₂ + (q₀² - q₁² - q₂² + q₃²)v₃) : Fin 3 → ℝ

conjLin q v = conjMatrix q (v₁ v₂ v₃)ᵀ  -/
def conjMatrix (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix' (conjLin q)

-- 行列conjMatrix q は、q による共役作用を実装する
-- conjMatrix q v = conjLin q v
lemma conjMatrix_mulVec (q : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    conjMatrix q *ᵥ v = toVec (q * ofVec v * star q) :=
  LinearMap.toMatrix'_mulVec (conjLin q) v

-- 純虚四元数に対する共役作用の座標表示
lemma conjMatrix_mulVec_toVec (q x : ℍ[ℝ]) (hx : x.re = 0) :
    conjMatrix q *ᵥ toVec x = toVec (q * x * star q) := by
  rw [conjMatrix_mulVec, ofVec_toVec hx]

-- conjMatrix の具体
lemma conjMatrix_eq (q : ℍ[ℝ]) : conjMatrix q =
      !![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2,
          2 * (q.imI * q.imJ - q.re * q.imK),
          2 * (q.imI * q.imK + q.re * q.imJ);
         2 * (q.imI * q.imJ + q.re * q.imK),
          q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
          2 * (q.imJ * q.imK - q.re * q.imI);
         2 * (q.imI * q.imK - q.re * q.imJ),
          2 * (q.imJ * q.imK + q.re * q.imI),
          q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
  simp [conjMatrix, LinearMap.toMatrix'_apply, conjLin, ofVec, toVec] <;> ring

-- conjMatrix の各成分を引き出せるように
@[simp] lemma conjMatrix_00 (q : ℍ[ℝ]) :
    conjMatrix q 0 0 = q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 := by rw [conjMatrix_eq]; rfl
@[simp] lemma conjMatrix_01 (q : ℍ[ℝ]) :
    conjMatrix q 0 1 = 2 * (q.imI * q.imJ - q.re * q.imK) := by rw [conjMatrix_eq]; rfl
@[simp] lemma conjMatrix_02 (q : ℍ[ℝ]) :
    conjMatrix q 0 2 = 2 * (q.imI * q.imK + q.re * q.imJ) := by rw [conjMatrix_eq]; rfl
@[simp] lemma conjMatrix_10 (q : ℍ[ℝ]) :
    conjMatrix q 1 0 = 2 * (q.imI * q.imJ + q.re * q.imK) := by rw [conjMatrix_eq]; rfl
@[simp] lemma conjMatrix_11 (q : ℍ[ℝ]) :
    conjMatrix q 1 1 = q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2 := by rw [conjMatrix_eq]; rfl
@[simp] lemma conjMatrix_12 (q : ℍ[ℝ]) :
    conjMatrix q 1 2 = 2 * (q.imJ * q.imK - q.re * q.imI) := by rw [conjMatrix_eq]; rfl
@[simp] lemma conjMatrix_20 (q : ℍ[ℝ]) :
    conjMatrix q 2 0 = 2 * (q.imI * q.imK - q.re * q.imJ) := by rw [conjMatrix_eq]; rfl
@[simp] lemma conjMatrix_21 (q : ℍ[ℝ]) :
    conjMatrix q 2 1 = 2 * (q.imJ * q.imK + q.re * q.imI) := by rw [conjMatrix_eq]; rfl
@[simp] lemma conjMatrix_22 (q : ℍ[ℝ]) :
    conjMatrix q 2 2 = q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2 := by rw [conjMatrix_eq]; rfl

-- conjMatrix の準同型性
-- 積の構造を保つ
lemma conjMatrix_mul (p q : ℍ[ℝ]) : conjMatrix (p * q) = conjMatrix p * conjMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;>
  simp [conjMatrix_eq, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

-- 単位元
@[simp] lemma conjMatrix_one : conjMatrix (1 : ℍ[ℝ]) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

-- 逆元
@[simp] lemma conjMatrix_neg (q : ℍ[ℝ]) : conjMatrix (-q) = conjMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- IsUnitQ q とは q ∈ ℍ[ℝ] の大きさが 1 であるということ(単位四元数) i.e. ‖q‖ = 1 -/
def IsUnitQ (q : ℍ[ℝ]) : Prop := q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1

-- IsUnitQ q ↔ ‖q‖ = 1
lemma isUnitQ_iff_normSq (q : ℍ[ℝ]) : IsUnitQ q ↔ Quaternion.normSq q = 1 := by
  rw [IsUnitQ, Quaternion.normSq_def']

-- 単位四元数同士の積もまた単位四元数
lemma IsUnitQ.mul {p q : ℍ[ℝ]} (hp : IsUnitQ p) (hq : IsUnitQ q) : IsUnitQ (p * q) := by
  rw [isUnitQ_iff_normSq] at hp hq ⊢  -- at ⊢ でgoalにも適用
  rw [map_mul, hp, hq, one_mul]

-- q が単位四元数ならば, conjMatrix q は転置行列との積が単位行列になる i.e. 直交行列 O(3)
lemma conjMatrix_mul_transpose {q : ℍ[ℝ]} (hq : IsUnitQ q) :
    conjMatrix q * (conjMatrix q)ᵀ = 1 := by
  have h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := hq
  ext i j; fin_cases i <;> fin_cases j <;>
  simp [conjMatrix_eq, Matrix.mul_apply, Fin.sum_univ_three] <;>
  first       -- 以下のタクティクを上から順に試して、成功したら終了、失敗したら次のタクティクへ
    | ring1   -- 可換環における等式の場合
    -- goalを仮定の(不)等式などを使った線形結合でかく
    | linear_combination (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 + 1) * h

-- 逆もまた成り立つ
lemma conjMatrix_transpose_mul {q : ℍ[ℝ]} (hq : IsUnitQ q) :
    (conjMatrix q)ᵀ * conjMatrix q = 1 := by
  have h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := hq
  ext i j; fin_cases i <;> fin_cases j <;>
  simp [conjMatrix_eq, Matrix.mul_apply, Fin.sum_univ_three] <;>
  first
    | ring1
    | linear_combination (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 + 1) * h

-- q が単位四元数ならば, conjMatrix q の行列式が1
-- 直交行列の行列式は -1 or 1 → 鏡映を含まない
lemma conjMatrix_det {q : ℍ[ℝ]} (hq : IsUnitQ q) : (conjMatrix q).det = 1 := by
  have h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := hq
  simp [conjMatrix_eq, Matrix.det_fin_three]
  linear_combination ((q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ^ 2 +
    (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) + 1) * h


-- IsUnitQ q → conjMatrix q が単位行列になるのは, q = 1 or q = -1 のときのみ.
lemma conjMatrix_eq_one_iff {q : ℍ[ℝ]} (hq : IsUnitQ q) :
    conjMatrix q = 1 ↔ q = 1 ∨ q = -1 := by
  have h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := hq
  constructor
  · intro hM
    have e00 := congrFun (congrFun hM 0) 0  -- conjmatrix q の 0 0 成分
    have e11 := congrFun (congrFun hM 1) 1  -- conjMatrix q の 1 1 成分
    have e22 := congrFun (congrFun hM 2) 2  -- conjMatrix q の 2 2 成分
    simp at e00 e11 e22  -- conjMatrix q の対角成分
    have hb : q.imI = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    have hc : q.imJ = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    have hd : q.imK = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    have ha : q.re = 1 ∨ q.re = -1 := by
      have hfac : (q.re - 1) * (q.re + 1) = 0 := by rw [hb, hc, hd] at h; nlinarith
      rcases mul_eq_zero.mp hfac with h' | h'
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases ha with ha | ha
    · left; apply Quaternion.ext <;> simp [ha, hb, hc, hd]
    · right; apply Quaternion.ext <;> simp [ha, hb, hc, hd]
  · rintro (rfl | rfl) <;> simp


/- `SO(3) への全射性` -/

-- 3次元単位ベクトルが与えられたとき, ある単位四元数が存在して, その回転行列の第3列目が(v0 v1 v2)ᵀ に一致する.
lemma exists_conjMatrix_col2 {v0 v1 v2 : ℝ} (h : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 1) :
    ∃ q : ℍ[ℝ], IsUnitQ q ∧ conjMatrix q 0 2 = v0 ∧ conjMatrix q 1 2 = v1 ∧
      conjMatrix q 2 2 = v2 := by
  rcases eq_or_ne v2 (-1) with hv2 | hv2  -- v2 = -1 → (0, 0, -1) の場合を回避 → 1 + v2 ≠ 0
  · have hv0 : v0 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1]
    have hv1 : v1 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1]
    exact ⟨⟨0, 1, 0, 0⟩, by simp [IsUnitQ], by simp [hv0], by simp [hv1], by simp [hv2]⟩
  · have hge : -1 ≤ v2 := by nlinarith [sq_nonneg v0, sq_nonneg v1, sq_nonneg (v2 + 1)]
    have hpos : 0 < 2 * (1 + v2) := by
      rcases hge.lt_or_eq with h' | h'
      · linarith
      · exact absurd h'.symm hv2
    have hn2 : Real.sqrt (2 * (1 + v2)) ^ 2 = 2 * (1 + v2) := Real.sq_sqrt hpos.le
    have hnpos : 0 < Real.sqrt (2 * (1 + v2)) := Real.sqrt_pos.mpr hpos
    have hne : Real.sqrt (2 * (1 + v2)) ≠ 0 := ne_of_gt hnpos
    set n := Real.sqrt (2 * (1 + v2)) with hn  -- √(2 * (1 + v2)) ∈ ℝ より n = √(2 * (1 + v2)).
    refine ⟨⟨(1 + v2) / n, -v1 / n, v0 / n, 0⟩, ?_, ?_, ?_, ?_⟩  -- q = (1 + v2) / n - (v1 / n)i + (v0 / n)j + 0
    · show ((1 + v2) / n) ^ 2 + (-v1 / n) ^ 2 + (v0 / n) ^ 2 + (0 : ℝ) ^ 2 = 1
      field_simp
      nlinarith [hn2, h]
    · rw [conjMatrix_02]
      show 2 * (-v1 / n * 0 + (1 + v2) / n * (v0 / n)) = v0
      field_simp
      linear_combination (-v0) * hn2
    · rw [conjMatrix_12]
      show 2 * (v0 / n * 0 - (1 + v2) / n * (-v1 / n)) = v1
      field_simp
      linear_combination (-v1) * hn2
    · rw [conjMatrix_22]
      show ((1 + v2) / n) ^ 2 - (-v1 / n) ^ 2 - (v0 / n) ^ 2 + (0 : ℝ) ^ 2 = v2
      field_simp
      nlinarith [hn2, h]


-- 第3列目が(0, 0, 1)の回転行列R ∈ SO(3) はある単位四元数から生成される
-- R はz軸周りの回転行列
lemma exists_conjMatrix_of_col2_eq_e2 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : Rᵀ * R = 1) (hdet : R.det = 1)
    (h02 : R 0 2 = 0) (h12 : R 1 2 = 0) (h22 : R 2 2 = 1) :
    ∃ q : ℍ[ℝ], IsUnitQ q ∧ conjMatrix q = R := by
  have e : ∀ i j, (Rᵀ * R) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by rw [hR]
  have e20 := e 2 0  -- Rᵀ * R = 1 から (Rᵀ * R) の任意の成分は単位行列の各成分と等しい → R₂₀ = 0
  have e21 := e 2 1  -- R₂₁ = 0
  have e00 := e 0 0  -- R₀₀² + R₁₀² = 1
  have e11 := e 1 1  -- R₀₁² + R₁₁² = 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, h02, h12, h22] at e20 e21 e00 e11
  have hdet' : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by
    rw [Matrix.det_fin_three] at hdet
    rw [h02, h12, h22, e20, e21] at hdet
    linarith
  -- R = (Rᵢⱼ) (0 ≤ i ≤ 2, 0 ≤ j ≤ 2) として, Rᵀ * R = 1 からわかる
  -- (R 0 0)² + (R 1 0)² = 1 = (R 0 1)² + (R 1 1)² ∧ (R 0 0 * R 1 1 - R 0 1 * R 1 0) = 1
  -- → (R 1 1 - R 0 0)² + (R 0 1 + R 1 0)² = 0
  have h11 : R 1 1 = R 0 0 := by nlinarith [sq_nonneg (R 1 1 - R 0 0), sq_nonneg (R 0 1 + R 1 0)]
  have h01 : R 0 1 = -R 1 0 := by nlinarith [sq_nonneg (R 1 1 - R 0 0), sq_nonneg (R 0 1 + R 1 0)]
  have hcs : R 0 0 ^ 2 + R 1 0 ^ 2 = 1 := by rw [e20] at e00; linear_combination e00
  rcases eq_or_ne (R 0 0) (-1) with hc | hc  -- R 0 0 = -1 で場合分け
  · have hs : R 1 0 = 0 := by nlinarith
    refine ⟨⟨0, 0, 0, 1⟩, by simp [IsUnitQ], ?_⟩  -- q = k
    ext i j; fin_cases i <;> fin_cases j <;>
    simp [h02, h12, h22, e20, e21, hc, hs, h11, h01]
  · have hcge : -1 ≤ R 0 0 := by nlinarith [sq_nonneg (R 1 0), sq_nonneg (R 0 0 + 1)]
    have hpos : 0 < (1 + R 0 0) / 2 := by
      rcases hcge.lt_or_eq with h' | h'
      · linarith
      · exact absurd h'.symm hc
    have hw2 : Real.sqrt ((1 + R 0 0) / 2) ^ 2 = (1 + R 0 0) / 2 := Real.sq_sqrt hpos.le
    have hwpos : 0 < Real.sqrt ((1 + R 0 0) / 2) := Real.sqrt_pos.mpr hpos
    set w := Real.sqrt ((1 + R 0 0) / 2) with hwdef
    have hwne : w ≠ 0 := ne_of_gt hwpos
    set z := R 1 0 / (2 * w) with hzdef
    have hz2 : z ^ 2 = (1 - R 0 0) / 2 := by
      rw [hzdef, div_pow]
      rw [show (2 * w) ^ 2 = 4 * w ^ 2 by ring, hw2]
      field_simp
      rw [div_eq_iff (show (1 + R 0 0) ≠ 0 from fun hz => hc (by linarith))]
      linear_combination 4 * hcs
    have hwz : 2 * (w * z) = R 1 0 := by
      rw [hzdef]
      field_simp
    refine ⟨⟨w, 0, 0, z⟩, ?_, ?_⟩
    · show w ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + z ^ 2 = 1
      rw [hw2, hz2]; ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
      simp [h02, h12, h22, e20, e21, h11, h01] <;>
      linarith [hw2, hz2, hwz]


-- 任意の回転行列 R ∈ SO(3) は, ある単位四元数 q ∈ ℍ[ℝ] の作用として表される
theorem exists_conjMatrix {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : Rᵀ * R = 1) (hdet : R.det = 1) :
    ∃ q : ℍ[ℝ], IsUnitQ q ∧ conjMatrix q = R := by
  have e : ∀ i j, (Rᵀ * R) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by rw [hR]
  have hcol : R 0 2 ^ 2 + R 1 2 ^ 2 + R 2 2 ^ 2 = 1 := by  -- 左辺の 2 2 成分
    have := e 2 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    nlinarith [this]
  obtain ⟨q₁, hq₁, hc0, hc1, hc2⟩ := exists_conjMatrix_col2 hcol  -- ∃ q₁ ∈ U, s.t. conjMatrix q₁ の第3列目が R の第3列目と一致する
  set M := conjMatrix q₁ with hMdef  -- M := conjMatrix q₁
  have hM : Mᵀ * M = 1 := conjMatrix_transpose_mul hq₁
  have hM' : M * Mᵀ = 1 := conjMatrix_mul_transpose hq₁
  set N := Mᵀ * R with hNdef  -- N := Mᵀ * R
  have hNN : Nᵀ * N = 1 := by  -- (Mᵀ * R)ᵀ * (Mᵀ * R) = 1
    rw [hNdef, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc M Mᵀ R, hM', Matrix.one_mul, hR]
  have hNdet : N.det = 1 := by  -- det(Mᵀ * R) = det(Mᵀ) * det(R) = det(M) * det(R) = 1 * 1 = 1
    rw [hNdef, Matrix.det_mul, Matrix.det_transpose, hMdef, conjMatrix_det hq₁, hdet, one_mul]
  have hcolN : ∀ i, N i 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by  -- N の第3列目は単位行列の第3列目と一致する
    intro i
    have : N i 2 = (Mᵀ * M) i 2 := by
      rw [hNdef]
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
      rw [← hc0, ← hc1, ← hc2]
    rw [this, hM]
  obtain ⟨q₂, hq₂, hq₂R⟩ := exists_conjMatrix_of_col2_eq_e2 hNN hNdet
    (by simpa using hcolN 0) (by simpa using hcolN 1) (by simpa using hcolN 2)
  refine ⟨q₁ * q₂, ?_, ?_⟩
  · exact hq₁.mul hq₂
  · rw [conjMatrix_mul, hq₂R, hNdef, ← hMdef, ← Matrix.mul_assoc, hM', Matrix.one_mul]

/- 仮定を R ∈ SO(3) のみに -/
theorem exists_conjMatrix_SO (R : SO 3) :
    ∃ q : ℍ[ℝ], IsUnitQ q ∧ conjMatrix q = (R : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h := R.2
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff'] at h
  exact exists_conjMatrix h.1 h.2

/-  q = a + bi + cj + dk ∈ U → a² + (b² + c² + d²) = 1 = cos²θ + sin²θ
    a = cosθ, √(b² + c² + d²) = sinθ なる θ ∈ [0, π] がただ一つ定まる.
    ここで, I := (1 / √(b² + c² + d²)) * (bi + cj + dk) = b'i + c'j + d'k (正規化) とする.
    I² = -1 を満たし、虚数単位 i とみなせる. q = cosθ + simθI と表せる.
    I に沿って, 標準直交基底 J, K を作り, それぞれに r_q を作用させる. (四元数の規則を満たす)
    r_q q I = I, r_q q J = (cos2θ)J + (sin2θ)K, r_q q K = (-sin2θ)J + (cos2θ)K
    ∴ (r_q q J, r_q q K)ᵗ = !![cos2θ, sin2θ; -sin2θ, cos2θ] * (J, K)ᵗ
    → r_q q x は I で定義される軸の周りに, JK平面(R²) を 2θ 回転させる変換
    軸を一つ決めて(= I), 回転を φ ∈ [0, 2π]とすると, θ = φ/2, q = cos(φ/2) + sin(φ/2)I とすれば
    SO 3 の任意の元を表せる → 全射性
    ker h = {q ∈ U | h q = r_q q x = q * x * qᴴ = x} (SO3 の単位元は恒等変換)
    θ = 0, π のとき i.e. q = -1, 1. -/


/-- `実四元数 ℝ`  -/
def real := {x : ℍ[ℝ] | x.im = 0}  -- ∧ x.imJ = 0 ∧ x.imK = 0} -- {x.im = 0}?

/-- `純虚四元数`, ℝ³ とみなせる` -/
def PureImaginary := {x : ℍ[ℝ] | x.re = 0}

variable (q : U) (x : PureImaginary)

/-- U の ℝ³ への作用 -/
def r_q (q : ℍ[ℝ]) (x : ℍ[ℝ]) : ℍ[ℝ] := (q : ℍ[ℝ]) * x * (star q : ℍ[ℝ])

/-- r_q  は純虚四元数を保つ -/
lemma r_q_pureim (q : U) (x : PureImaginary) : r_q q x ∈ PureImaginary := by
  have h : x.val.re = 0 := x.prop
  simp [r_q, PureImaginary, h]; ring_nf


-- /-- h(q) = r_q(x) と定義 -/  このhではなく, hMatが必要
-- def h (q : ℍ[ℝ]) : ℍ[ℝ] → ℍ[ℝ] := fun x => r_q q x

-- /-- h が準同型写像であること -/
-- lemma h_homomor (q p : U) : h (q * p) = h q ∘ h p := by
--   funext x
--   simp [h, r_q, Function.comp_apply]
--   noncomm_ring

/-- 長さを変えない isometry -/
lemma isometry (q : U) (x : PureImaginary) : ‖r_q q x‖ = ‖x.val‖ := by
  have hqSq : Quaternion.normSq q.val = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self]
    norm_num
  have hSq : ‖r_q q x‖ * ‖r_q q x‖ = ‖x.val‖ * ‖x.val‖ := by
    repeat rw [← Quaternion.normSq_eq_norm_mul_self]
    rw [r_q, map_mul, map_mul, hqSq, one_mul, normSq_star, hqSq, mul_one]
  nlinarith [norm_nonneg (r_q q x), norm_nonneg x.val]

/- 虚部の大きさ -/
def imagNorm (q : ℍ[ℝ]) : ℝ :=
  Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)

/-- q = a + (bi + cj + dk) ∈ U の偏角, θ = arccos(a) ∈ [0, π], ‖a‖ ≤ 1 -/
def quaternionAngle (q : U) : ℝ := Real.arccos q.val.re

/-- (0 でない) q ∈ U の虚部の正規化, 回転軸 -/
def quaternionAxis (q : U) : ℍ[ℝ] := (imagNorm q)⁻¹ • q.val.im

/-- q ∈ U, normSq = q * star q -/
lemma unitQuaternion_normSq (q : U) : Quaternion.normSq q.val = 1 := by
  norm_num [Quaternion.normSq_eq_norm_mul_self]

/-- q = a + bi + cj + dk ∈ U → a² + b² + c² + d² = 1 -/
lemma unitQuaternion_coordinate_equation (q : U) :
    q.val.re ^ 2 + (q.val.imI ^ 2 + q.val.imJ ^ 2 + q.val.imK ^ 2) = 1 := by
  have := unitQuaternion_normSq q
  simp [normSq] at this
  linarith


/-- q ∈ U の偏角が [0, π] であること, Icc : Interval Closed Closed -/
lemma quaternionAngle_mem (q : U) : quaternionAngle q ∈ Set.Icc (0 : ℝ) Real.pi := by
  rw [quaternionAngle]
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩


/-- q = a + bi + cj + dk ∈ U, a = cosθ であること -/
lemma quaternionAngle_cos (q : U) : Real.cos (quaternionAngle q) = q.val.re := by
  rw [quaternionAngle]
  apply Real.cos_arccos  -- cos (arccos x) = x, x ∈ [-1, 1] を使う
  · have h := unitQuaternion_normSq q
    simp [Quaternion.normSq] at h
    nlinarith [sq_nonneg (q.val.re + 1)]  -- (a + 1)² = a² + 2a + 1 ≥ 0 ∧ a² ≤ 1 → a ≥ -1
  · have h := unitQuaternion_normSq q
    simp [Quaternion.normSq] at h
    nlinarith [sq_nonneg (q.val.re - 1)]


/-- q = a + bi + cj + dk ∈ U, sinθ = √(b² + c² + d²) であること -/
lemma quaternionAngle_sin (q : U) :
    Real.sin (quaternionAngle q) = imagNorm q.val := by
  rw [quaternionAngle, imagNorm, Real.sin_arccos]  -- θ = arccos x, cos θ = x
  congr 1
  have h := unitQuaternion_coordinate_equation q
  linarith


/-- cosθ = a なる θ ∈ [0, π] が唯一つ定まること -/
lemma quaternionAngle_unique (q : U) (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hcos : Real.cos θ = q.val.re) : θ = quaternionAngle q := by
  rw [quaternionAngle, ← hcos]
  exact (Real.arccos_cos hθ.1 hθ.2).symm


/-- 正規化した回転軸は純虚四元数 -/
lemma quaternionAxis_re (q : U) : (quaternionAxis q) ∈ PureImaginary := by
  simp [PureImaginary, quaternionAxis]


/-- 虚部が0でないならば, 正規化した回転軸は単位ベクトル -/
lemma quaternionAxis_normSq (q : U) (h : imagNorm q.val ≠ 0) :
    Quaternion.normSq (quaternionAxis q) = 1 := by
  simp [quaternionAxis, imagNorm, Quaternion.normSq_def]
  ring_nf
  have hsum : q.val.imI ^ 2 + q.val.imJ ^ 2 + q.val.imK ^ 2 ≥ 0 := by
    linarith [sq_nonneg (q.val.imI), sq_nonneg (q.val.imJ), sq_nonneg (q.val.imK)]
  have hsum_pos : q.val.imI ^ 2 + q.val.imJ ^ 2 + q.val.imK ^ 2 > 0 := by
    contrapose! h
    rw [imagNorm, Real.sqrt_eq_zero_of_nonpos h]
  rw [inv_pow, Real.sq_sqrt hsum]
  field_simp


/-- 回転軸を2乗すると -1 -/
lemma quaternionAxis_sq (q : U) (h : imagNorm q.val ≠ 0) :
    quaternionAxis q ^ 2 = (-1 : ℍ[ℝ]) := by
  have hNorm := quaternionAxis_normSq q h
  have hRe : (quaternionAxis q).re = 0 := quaternionAxis_re q
  simp only [sq]
  simp [Quaternion.normSq] at hNorm
  rw [hRe] at hNorm
  simp [Quaternion.ext_iff, hRe]
  exact ⟨by linarith, by ring, by ring, by ring⟩


/-- q ∈ U (虚部が0でない) は q = cosθ + sinθI (θ ∈ [0, π]) と表せる -/
lemma unitQuaternion_axis_angle (q : U) (h : imagNorm q.val ≠ 0) :
    q.val = (Real.cos (quaternionAngle q) : ℍ[ℝ]) +
      Real.sin (quaternionAngle q) • quaternionAxis q := by
  rw [quaternionAngle_cos, quaternionAngle_sin, quaternionAxis]
  rw [smul_smul, mul_inv_cancel₀ h, one_smul, re_add_im]


/-- 四元数の正規直交基底とその乗法規則. I を固定し, それに準じて J, K を作れる
`I² = J² = K² = -1` and `IJ = K`, `JK = I`, `KI = J`. -/
structure QuaternionFrame where
  I : ℍ[ℝ]  -- 単位純虚四元数
  J : ℍ[ℝ]
  K : ℍ[ℝ]
  star_I : star I = -I
  star_J : star J = -J
  star_K : star K = -K
  I_sq : I * I = -1
  J_sq : J * J = -1
  K_sq : K * K = -1
  IJ : I * J = K
  JI : J * I = -K
  JK : J * K = I
  KJ : K * J = -I
  KI : K * I = J
  IK : I * K = -J
  -- `IJK : I * J * K = -1`


/-- 上の基底を F とし, q ∈ U を改めて定める -/
def frameQuaternion (F : QuaternionFrame) (θ : ℝ) : ℍ[ℝ] :=
  (Real.cos θ : ℍ[ℝ]) + Real.sin θ • F.I

/-- star q = cosθ - sinθI -/
lemma frameQuaternion_star (F : QuaternionFrame) (θ : ℝ) :
    star (frameQuaternion F θ) = (Real.cos θ : ℍ[ℝ]) - Real.sin θ • F.I := by
  simp [frameQuaternion, F.star_I, sub_eq_add_neg]


/-- q = cosθ + sinθI → ‖q‖² = 1 → q ∈ U -/
lemma frameQuaternion_normSq (F : QuaternionFrame) (θ : ℝ) :
    Quaternion.normSq (frameQuaternion F θ) = 1 := by
  rw [Quaternion.normSq_def, frameQuaternion_star]
  simp [frameQuaternion, mul_sub, add_mul, Quaternion.re_add, Quaternion.re_sub,
    Quaternion.re_mul, Quaternion.re_smul, Quaternion.re_coe, Quaternion.imI_coe,
    Quaternion.imJ_coe, Quaternion.imK_coe, zero_mul, mul_zero, sub_zero]
  have hs := congrArg (fun x : ℍ[ℝ] => x.re) F.I_sq
  have hr := congrArg (fun x : ℍ[ℝ] => x.re) F.star_I
  simp only [Quaternion.re_mul, Quaternion.re_neg, Quaternion.re_one, Quaternion.re_star] at hs hr
  nlinarith [Real.sin_sq_add_cos_sq θ]


/-- r_q q I = (cosθ + sinθI) * I * (cosθ - sinθI) = I → I は回転軸 -/
lemma frame_conj_I (F : QuaternionFrame) (θ : ℝ) :
    r_q (frameQuaternion F θ) F.I = F.I := by
  have hre : F.I.re = 0 := by
    have h := congrArg (fun x : ℍ[ℝ] => x.re) F.star_I
    simp at h
    linarith
  have hn : F.I.imI ^ 2 + F.I.imJ ^ 2 + F.I.imK ^ 2 = 1 := by
    have h := congrArg (fun x : ℍ[ℝ] => x.re) F.I_sq
    simp [hre] at h
    nlinarith [h]
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [r_q, frameQuaternion_star, frameQuaternion]
  apply Quaternion.ext <;> simp [hre]
  · ring
  · linear_combination (Real.sin θ ^ 2 * F.I.imI) * hn + F.I.imI * hsc
  · linear_combination (Real.sin θ ^ 2 * F.I.imJ) * hn + F.I.imJ * hsc
  · linear_combination (Real.sin θ ^ 2 * F.I.imK) * hn + F.I.imK * hsc


/-- r_q(J) = (cos2θ)J + (sin2θ)K → JK平面で2θ回転 -/
lemma frame_conj_J (F : QuaternionFrame) (θ : ℝ) :
    r_q (frameQuaternion F θ) F.J = Real.cos (2 * θ) • F.J + Real.sin (2 * θ) • F.K := by
  rw [frameQuaternion, r_q, star_add, star_coe, Quaternion.star_smul, F.star_I]
  simp only [add_mul, mul_add, mul_assoc, smul_mul_assoc, mul_smul_comm]
  simp only [mul_neg, F.JI, neg_neg, F.IK, smul_neg, smul_add]
  have h1 : ∀ (q : ℍ[ℝ]) (r : ℝ), q * ↑r = r • q := by
    intro q r
    rw [show (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) by simp [Quaternion.ext_iff]]
    rw [mul_smul_comm, mul_one]
  have h2 : ∀ (q : ℍ[ℝ]) (r : ℝ), ↑r * q = r • q := by
    intro q r
    rw [show (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) by simp [Quaternion.ext_iff]]
    rw [smul_mul_assoc, one_mul]
  rw [h1 F.J (Real.cos θ)]
  simp only [mul_smul_comm]
  rw [h2 F.J (Real.cos θ), h2 F.K (Real.cos θ)]
  rw [smul_smul, Real.sin_two_mul, Real.cos_two_mul', F.IJ]
  module  -- 一次結合の等式の証明


/-- r_q(K) = (-sin2θ)J + (cos2θ)K → JK平面で2θ回転 -/
lemma frame_conj_K (F : QuaternionFrame) (θ : ℝ) :
    r_q (frameQuaternion F θ) F.K = (-Real.sin (2 * θ)) • F.J + Real.cos (2 * θ) • F.K := by
  rw [frameQuaternion, r_q, star_add, star_coe, Quaternion.star_smul, neg_smul, F.star_I]
  simp only [add_mul, mul_add, mul_assoc, smul_mul_assoc, mul_smul_comm]
  simp only [mul_neg, F.KI, smul_neg, smul_add, F.IJ]
  have h1 : ∀ (q : ℍ[ℝ]) (r : ℝ), q * ↑r = r • q := by
    intro q r
    rw [show (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) by simp [Quaternion.ext_iff]]
    rw [mul_smul_comm, mul_one]
  simp only [h1 (F.K) (Real.cos θ), Algebra.mul_smul_comm]
  have h2 : ∀ (q : ℍ[ℝ]) (r : ℝ), ↑r * q = r • q := by
    intro q r
    rw [show (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) by simp [Quaternion.ext_iff]]
    rw [smul_mul_assoc, one_mul]
  rw [h2 (F.K) (Real.cos θ), h2 (F.J) (Real.cos θ)]
  rw [F.IK, smul_neg, Real.sin_two_mul, Real.cos_two_mul']
  module


/-- 3次元空間における「任意の軸I周りの角度φの回転」は, 対応する単位四元数 q = cos(φ/2) + sin(φ/2)I
    による共役作用 x ↦ q * x * star q として表せる. 全射性 -/
theorem frameRotation_represented (F : QuaternionFrame) (φ : ℝ) :
    ∃ q : U, q.val = frameQuaternion F (φ / 2) ∧ r_q q F.I = F.I ∧
          r_q q F.J = Real.cos φ • F.J + Real.sin φ • F.K ∧
          r_q q F.K = (-Real.sin φ) • F.J + Real.cos φ • F.K := by
  let q : U := ⟨frameQuaternion F (φ / 2), by
    have hs : ‖frameQuaternion F (φ / 2)‖ * ‖frameQuaternion F (φ / 2)‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self]
      exact frameQuaternion_normSq F (φ / 2)
    constructor <;>
    simp only [star_mul_self, self_mul_star, normSq_eq_norm_mul_self, hs, coe_one]⟩
  refine ⟨q, rfl, ?_, ?_, ?_⟩
  · exact frame_conj_I F (φ / 2)
  · simpa only [show 2 * (φ / 2) = φ by ring] using frame_conj_J F (φ / 2)
  · simpa only [show 2 * (φ / 2) = φ by ring] using frame_conj_K F (φ / 2)


/-- ker h = {-1, 1} であること, 回転群の単位元は恒等変換 -/
lemma conjugation_kernel (q : U) :
    (∀ x : PureImaginary, r_q q x = x.val) ↔ q.val = (1 : ℍ[ℝ]) ∨ q.val = (-1 : ℍ[ℝ]) := by
  constructor
  · intro h
    let qi : PureImaginary := ⟨(⟨0, 1, 0, 0⟩ : ℍ[ℝ]), by rfl⟩  -- i
    let qj : PureImaginary := ⟨(⟨0, 0, 1, 0⟩ : ℍ[ℝ]), by rfl⟩  -- j
    have hqI : q.val * ⟨0, 1, 0, 0⟩ * star q.val = ⟨0, 1, 0, 0⟩ := by  -- q * i * star q = i, i ∈ PureImaginary
      specialize h qi; exact h
    have hqJ : q.val * ⟨0, 0, 1, 0⟩ * star q.val = ⟨0, 0, 1, 0⟩ := by  -- q * j * star q = j
      specialize h qj; exact h
    have hq_normSq : Quaternion.normSq q.val = 1 := unitQuaternion_normSq q
    have h_comm_I : q.val * ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ * q.val := by  -- q * i = i * q
      have : q.val * ⟨0, 1, 0, 0⟩ * star q.val * q.val = ⟨0, 1, 0, 0⟩ * q.val := by
        rw [hqI]
      simp [mul_assoc] at this  -- star q * q = 1
      exact this
    have h_comm_J : q.val * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 1, 0⟩ * q.val := by  -- q * j = j * q
      have : q.val * ⟨0, 0, 1, 0⟩ * star q.val * q.val = ⟨0, 0, 1, 0⟩ * q.val := by
        rw [hqJ]
      simp [mul_assoc] at this
      exact this
    have h_eq_I := Quaternion.ext_iff.mp h_comm_I
    have h_eq_J := Quaternion.ext_iff.mp h_comm_J
    obtain ⟨h_I_re, h_I_i, h_I_j, h_I_k⟩ := h_eq_I
    obtain ⟨h_J_re, h_J_i, h_J_j, h_J_k⟩ := h_eq_J
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      zero_mul, one_mul, add_zero, mul_zero] at h_I_re h_I_i h_I_j h_I_k h_J_re h_J_i h_J_j h_J_k
    have h_imK : q.val.imK = 0 := by linarith
    have h_imJ : q.val.imJ = 0 := by linarith
    have h_imI : q.val.imI = 0 := by linarith
    have h_re_sq : q.val.re ^ 2 = 1 := by
      have := unitQuaternion_coordinate_equation q
      rw [h_imI, h_imJ, h_imK, zero_pow (by norm_num), add_zero, add_zero, add_zero] at this
      exact this
    have h_re : q.val.re = 1 ∨ q.val.re = -1 := sq_eq_one_iff.mp h_re_sq
    rcases h_re with h_re | h_re
    · left; exact Quaternion.ext_iff.mpr ⟨h_re, h_imI, h_imJ, h_imK⟩
    · right; rw [Quaternion.ext_iff]; simp [h_re, h_imI, h_imJ, h_imK]
  · intro h x
    rcases h with hq | hq <;> simp [r_q, hq]

-- -1 ∈ U
def minusone : U := ⟨-1, by constructor <;> simp⟩

-- plusminusone = {-1, 1} ⊆ U
def plusminusone : Subgroup U := Subgroup.closure {minusone}

/-! ### 単位四元数から SO(3) への準同型 -/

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
