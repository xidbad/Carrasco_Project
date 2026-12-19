import SL3.Section3_3.Hessian

/-! §3.4 pp.45–49. 単純群の候補 H, I の行列表示。 -/
open Matrix
noncomputable section

-- 原始5乗根とその逆数を使う対角生成元 H₁ を定める。
def sl3H1 : SL3C := ⟨!![1,0,0;0,sl3Root 5 ^ 4,0;0,0,sl3Root 5], by
  simp [det_fin_three,← pow_succ]
  exact (Complex.isPrimitiveRoot_exp 5 (by decide)).pow_eq_one⟩

-- H₃ の成分に使う定数 (−1−√5)/2 を定める。
def sl3S5 : ℂ := (-1 - (Real.sqrt 5 : ℂ)) / 2
-- H₃ の成分に使う定数 (−1+√5)/2 を定める。
def sl3T5 : ℂ := (-1 + (Real.sqrt 5 : ℂ)) / 2

/-- H₃ と §3.5 の W に共通する行列。 -/
def sl3Golden (x y : ℂ) (h : x*y = 1) : SL3C :=
  ⟨(Real.sqrt 5 : ℂ)⁻¹ • !![1,x,x;2*y,sl3S5,sl3T5;2*y,sl3T5,sl3S5], by
    have hr : (Real.sqrt 5 : ℂ)^2 = 5 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    have hn : (Real.sqrt 5 : ℂ) ≠ 0 := by intro e; rw [e] at hr; norm_num at hr
    rw [det_smul,Fintype.card_fin,inv_pow,inv_mul_eq_one₀ (pow_ne_zero 3 hn)]
    simp [det_fin_three,sl3S5,sl3T5]
    linear_combination (Real.sqrt 5 : ℂ) * hr - 4 * (Real.sqrt 5 : ℂ) * h⟩

-- 共通の行列の定義にパラメータ 1、1 を代入して生成元 H₃ を定める。
def sl3H3 := sl3Golden 1 1 (by norm_num)
-- H₁、Q、H₃ が生成する群 H を定める。
def sl3H := Subgroup.closure ({sl3H1,sl3MinusSwap,sl3H3} : Set SL3C)

-- 原始7乗根の 1、2、4 乗を対角に並べた生成元 I₁ を定める。
def sl3I1 : SL3C := ⟨!![sl3Root 7,0,0;0,sl3Root 7 ^ 2,0;0,0,sl3Root 7 ^ 4], by
  simp [det_fin_three]
  have h : sl3Root 7 ^ 7 = 1 := (Complex.isPrimitiveRoot_exp 7 (by decide)).pow_eq_one
  linear_combination h⟩

-- 原始7乗根の4乗と3乗の差を係数 A とする。
def sl3A7 := sl3Root 7 ^ 4 - sl3Root 7 ^ 3
-- 原始7乗根の2乗と5乗の差を係数 B とする。
def sl3B7 := sl3Root 7 ^ 2 - sl3Root 7 ^ 5
-- 原始7乗根とその6乗の差を係数 C とする。
def sl3C7 := sl3Root 7 - sl3Root 7 ^ 6

/-- p.49 の平方根の符号を行列式が 1 になるよう固定する。 -/
def sl3Den7 := -(sl3A7 + sl3B7 + sl3C7)

-- 生成元 I₂ の正規化に使う分母の二乗は −7 である。
theorem sl3Den7_sq : sl3Den7 ^ 2 = -7 := by
  let z := sl3Root 7
  have hz : IsPrimitiveRoot z 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  have h : z^6 + z^5 + z^4 + z^3 + z^2 + z + 1 = 0 := by
    apply (mul_eq_zero.mp (show (z^6 + z^5 + z^4 + z^3 + z^2 + z + 1)*(z-1) = 0 by
      linear_combination hz.pow_eq_one)).resolve_right (sub_ne_zero.mpr (hz.ne_one (by decide)))
  unfold sl3Den7 sl3A7 sl3B7 sl3C7
  change (-((z^4-z^3)+(z^2-z^5)+(z-z^6))) ^ 2 = -7
  linear_combination (z^5 + 2*z^4 - z^3 + z - 6) * hz.pow_eq_one + h

-- 三つの係数を巡回させて並べ、正規化した生成行列 I₂ を定める。
def sl3I2 : SL3C := ⟨sl3Den7⁻¹ •
    !![sl3A7,sl3B7,sl3C7;sl3B7,sl3C7,sl3A7;sl3C7,sl3A7,sl3B7], by
  have hn : sl3Den7 ≠ 0 := by intro e; have h := sl3Den7_sq; rw [e] at h; norm_num at h
  have h : sl3A7*sl3B7 + sl3B7*sl3C7 + sl3C7*sl3A7 = 0 := by
    have he : sl3Root 7 ^ 7 = 1 := (Complex.isPrimitiveRoot_exp 7 (by decide)).pow_eq_one
    unfold sl3A7 sl3B7 sl3C7
    linear_combination (sl3Root 7 ^ 4 - sl3Root 7 ^ 3) * he
  rw [det_smul,Fintype.card_fin,inv_pow,inv_mul_eq_one₀ (pow_ne_zero 3 hn)]
  simp [sl3Den7,det_fin_three]
  linear_combination -3 * (sl3A7 + sl3B7 + sl3C7) * h⟩

-- I₁、T、I₂ が生成する群 I を定める。
def sl3I := Subgroup.closure ({sl3I1,sl3T,sl3I2} : Set SL3C)

end
