import SL3.Common.Center
import SL3.Section3_4.Simple

/-! §§3.5–3.6 pp.49–52. スカラー部分群と中心拡大。 -/
open Matrix
noncomputable section

-- H に SL(3, ℂ) の中心を加えた部分群 J を定める。
def sl3J := sl3H ⊔ sl3Center
-- I に SL(3, ℂ) の中心を加えた部分群 K を定める。
def sl3K := sl3I ⊔ sl3Center

-- 生成元 W の係数 λ₁ を (−1+i√15)/4 とおく。
def sl3Lambda1 : ℂ := (-1 + Complex.I * (Real.sqrt 15 : ℂ))/4
-- λ₁ の複素共役 (−1−i√15)/4 を λ₂ とおく。
def sl3Lambda2 : ℂ := (-1 - Complex.I * (Real.sqrt 15 : ℂ))/4
-- 互いに逆数である λ₁ と λ₂ を使って生成行列 W を定める。
def sl3W := sl3Golden sl3Lambda1 sl3Lambda2 (by
  have hr : (Real.sqrt 15 : ℂ)^2 = 15 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)
  unfold sl3Lambda1 sl3Lambda2
  linear_combination -(Real.sqrt 15 : ℂ)^2 * Complex.I_sq / 16 + hr / 16)

/-- p.51 の A₅ は §3.4.1 の H を用いる。 -/
def sl3L := sl3H ⊔ Subgroup.closure ({sl3W} : Set SL3C)

end

