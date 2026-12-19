import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Real.Sqrt

/-! # 定義12（pp. 10–11）

実四元数の標準基底・積・共役・ノルムの座標表示。
-/

open Quaternion

noncomputable section

/-- `ℍ[ℝ] : Type := Quaternion ℝ, a + b i + c j + d k (a, b, c, d ∈ ℝ)`
    `⟨a, b, c, d⟩` --/

-- i, j, k の定義
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

-- 四元数の虚数単位 j を定める。
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

-- 四元数の虚数単位 k を定める。
def qk : ℍ[ℝ]  := ⟨0, 0, 0, 1⟩


/-- 任意の四元数は実数係数の基底の線形結合として表される。 -/
lemma H_eq (a b c d : ℝ) :
    (⟨a, b, c, d⟩ : ℍ[ℝ]) = a • (1 : ℍ[ℝ]) + b • qi + c • qj + d • qk := by
  ext <;> simp [qi, qj, qk]


/-- 実数体上の4次元ベクトル空間である。 -/
lemma finrank_H : Module.finrank ℝ ℍ[ℝ] = 4 := by rw [finrank_eq_four]


/-`The multiplication law` -/

/-- `i² = -1`. -/
lemma qi_mul_qi : qi * qi = -1 := by rw [qi]; ext <;> simp

/-- `j² = -1`. -/
lemma qj_mul_qj : qj * qj = -1 := by rw [qj]; ext <;> simp

/-- `k² = -1`. -/
lemma qk_mul_qk : qk * qk = -1 := by rw [qk]; ext <;> simp

/-- `ij = k`. -/
lemma qi_mul_qj : qi * qj = qk := by rw [qi, qj, qk]; ext <;> simp

/-- `jk = i`. -/
lemma qj_mul_qk : qj * qk = qi := by rw [qi, qj, qk]; ext <;> simp

/-- `ki = j`. -/
lemma qk_mul_qi : qk * qi = qj := by rw [qi, qj, qk]; ext <;> simp

/-- `ji = -k`. -/
lemma qj_mul_qi : qj * qi = -qk := by rw [qi, qj, qk]; ext <;> simp

/-- `kj = -i`. -/
lemma qk_mul_qj : qk * qj = -qi := by rw [qi, qj, qk]; ext <;> simp

/-- `ik = -j`. -/
lemma qi_mul_qk : qi * qk = -qj := by rw [qi, qj, qk]; ext <;> simp

/-- 以上の6つの関係式は `ijk = -1` で表される. -/
theorem qi_mul_qj_mul_qk : qi * qj * qk = -1 := by rw [qi, qj, qk]; ext <;> simp

/- 加法 -/
def qadd (x y : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨x.re + y.re, x.imI + y.imI, x.imJ + y.imJ, x.imK + y.imK⟩


/- スカラー倍 -/
def qsmul (r : ℝ) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨r * x.re, r * x.imI, r * x.imJ, r * x.imK⟩


/- 乗法 -/
def qmul (x y : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨x.re * y.re - x.imI * y.imI - x.imJ * y.imJ - x.imK * y.imK,
   x.re * y.imI + x.imI * y.re + x.imJ * y.imK - x.imK * y.imJ,
   x.re * y.imJ - x.imI * y.imK + x.imJ * y.re + x.imK * y.imI,
   x.re * y.imK + x.imI * y.imJ - x.imJ * y.imI + x.imK * y.re⟩


/- 共役 -/
lemma conj_components (q : ℍ[ℝ]) :
    (star q).re = q.re ∧ (star q).imI = -q.imI ∧
      (star q).imJ = -q.imJ ∧ (star q).imK = -q.imK := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [re_star, imI_star, imJ_star, imK_star]


-- 四元数の4成分の平方和の平方根をノルムとする。
def norm (q : ℍ[ℝ]) : ℝ := Real.sqrt (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)

-- 四元数のノルムを自身と共役の積の実部の平方根で表す。
lemma norm_eq (q : ℍ[ℝ]) : norm q = Real.sqrt (q * star q).re := by
  rw [norm]; congr 1; simp; ring

/- q⁻¹ = star q / ‖q‖² -/
lemma inv_eq (q : ℍ[ℝ]) : q⁻¹ = (normSq q)⁻¹ • star q :=
  Quaternion.inv_def q


-- 四元数の積を共役すると、各因子の共役を逆順に掛けた積になる。
lemma star_mul_comm (q p : ℍ[ℝ]) : star (q * p) = star p * star q :=
  star_mul q p


/-- `ℍ[ℝ] = ℝ ⊕ ℝ³` -/
theorem real_add_imaginary (q : ℍ[ℝ]) :
    (↑q.re : ℍ[ℝ]) + (q - ↑q.re) = q ∧ (q - (↑q.re : ℍ[ℝ])).re = 0 := by
  refine ⟨by abel, by simp⟩

end
