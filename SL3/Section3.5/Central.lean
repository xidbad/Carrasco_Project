import SL3.Common.Center
import SL3.«Section3.4».Simple

/-! §§3.5–3.6 pp.49–52. スカラー部分群と中心拡大。 -/
open Matrix
noncomputable section

def sl3J := sl3H ⊔ sl3Center
def sl3K := sl3I ⊔ sl3Center

def sl3Lambda1 : ℂ := (-1 + Complex.I * (Real.sqrt 15 : ℂ))/4
def sl3Lambda2 : ℂ := (-1 - Complex.I * (Real.sqrt 15 : ℂ))/4
def sl3W := sl3Golden sl3Lambda1 sl3Lambda2 (by
  have hr : (Real.sqrt 15 : ℂ)^2 = 15 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)
  unfold sl3Lambda1 sl3Lambda2
  linear_combination -(Real.sqrt 15 : ℂ)^2 * Complex.I_sq / 16 + hr / 16)

/-- p.51 の A₅ は §3.4.1 の H を用いる。 -/
def sl3L := sl3H ⊔ Subgroup.closure ({sl3W} : Set SL3C)

end

