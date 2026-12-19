import SL3.Common.RootsOfUnity
import SL3.Section3_2.Imprimitive

/-! §3.3 pp.39–44. 注意30の特殊な C, D と三つの拡大。 -/
open Matrix
noncomputable section

-- 原始9乗根の二乗を ε とおく。
def sl3Epsilon := sl3Root 9 ^ 2

-- 原始3乗根 ω が満たす等式 1 + ω + ω² = 0 を示す。
theorem sl3Omega_sum : sl3Omega ^ 2 + sl3Omega + 1 = 0 := by
  have ne : sl3Omega ≠ 1 := (Complex.isPrimitiveRoot_exp 3 (by decide)).ne_one (by decide)
  apply (mul_eq_zero.mp (show (sl3Omega ^ 2 + sl3Omega + 1) * (sl3Omega - 1) = 0 by
    linear_combination sl3Omega_cube)).resolve_right (sub_ne_zero.mpr ne)

-- ε の三乗は ω² に等しい。
theorem sl3Epsilon_cube : sl3Epsilon ^ 3 = sl3Omega ^ 2 := by
  unfold sl3Epsilon sl3Omega sl3Root
  simp only [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

-- 1、ω、ω² を順に対角に並べた生成行列 S を定める。
def sl3S : SL3C := ⟨!![1,0,0;0,sl3Omega,0;0,0,sl3Omega^2], by
  simp [det_fin_three]; linear_combination sl3Omega_cube⟩
-- ε、ε、εω を順に対角に並べた生成行列 U を定める。
def sl3U : SL3C := ⟨!![sl3Epsilon,0,0;0,sl3Epsilon,0;0,0,sl3Epsilon*sl3Omega], by
  simp [det_fin_three]
  linear_combination sl3Omega * sl3Epsilon_cube + sl3Omega_cube⟩

/-- ω − ω² = i√3. -/
def sl3Den := sl3Omega - sl3Omega^2

-- フーリエ行列の正規化に使う分母の二乗は −3 である。
theorem sl3Den_sq : sl3Den^2 = -3 := by
  unfold sl3Den
  linear_combination (sl3Omega - 2) * sl3Omega_cube + sl3Omega_sum

-- 正規化の分母が零でないことを示す。
theorem sl3Den_ne : sl3Den ≠ 0 := by
  intro e
  have h := sl3Den_sq
  rw [e] at h
  norm_num at h

-- 原始3乗根から3次フーリエ行列を作る。
def sl3Fourier : Mat3C :=
  !![1,1,1;1,sl3Omega,sl3Omega^2;1,sl3Omega^2,sl3Omega]

-- フーリエ行列を行列式が 1 になるように正規化して V を定める。
def sl3V : SL3C := ⟨sl3Den⁻¹ • sl3Fourier, by
  rw [det_smul, Fintype.card_fin, inv_pow, inv_mul_eq_one₀ (pow_ne_zero 3 sl3Den_ne)]
  simp [sl3Fourier,det_fin_three]
  rw [pow_succ sl3Den 2,sl3Den_sq,sl3Den]
  linear_combination sl3Omega * sl3Omega_cube⟩

-- 第2・第3座標の交換行列に負号を付けた Q を定める。
def sl3MinusSwap := sl3Q (-1) (-1) (-1) (by norm_num)

/-- p.43. V² = Q, よって V を加えると D' も含まれる。 -/
theorem sl3V_sq : sl3V ^ 2 = sl3MinusSwap := by
  apply Subtype.ext
  rw [pow_two]
  change (sl3Den⁻¹ • sl3Fourier) * (sl3Den⁻¹ • sl3Fourier) = sl3MinusSwap.val
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,← sq,inv_pow,sl3Den_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl3Fourier,sl3MinusSwap,sl3Q] <;>
    first | ring1 | linear_combination sl3Omega_sum |
      linear_combination 2 * sl3Omega_cube / 3 |
      linear_combination sl3Omega * sl3Omega_cube + sl3Omega_sum

-- V を U で共役した行列を P とおく。
def sl3P := sl3U * sl3V * sl3U⁻¹
-- S と T で生成される部分群 C′ を定める。
def sl3C' := Subgroup.closure ({sl3S,sl3T} : Set SL3C)
-- C′ に Q を加えて生成される部分群 D′ を定める。
def sl3D' := Subgroup.closure ({sl3S,sl3T,sl3MinusSwap} : Set SL3C)
-- S、T、V が生成する部分群 E を定める。
def sl3E := Subgroup.closure ({sl3S,sl3T,sl3V} : Set SL3C)
-- E に P を加えて生成される部分群 F を定める。
def sl3F := Subgroup.closure ({sl3S,sl3T,sl3V,sl3P} : Set SL3C)
-- E に U を加えて生成される部分群 G を定める。
def sl3G := Subgroup.closure ({sl3S,sl3T,sl3V,sl3U} : Set SL3C)

-- 部分群の包含関係 C′ ≤ D′ ≤ E ≤ F ≤ G を示す。
theorem sl3HessianChain : sl3C' ≤ sl3D' ∧ sl3D' ≤ sl3E ∧ sl3E ≤ sl3F ∧ sl3F ≤ sl3G := by
  refine ⟨Subgroup.closure_mono (by intro x hx; simp at hx ⊢; tauto), (Subgroup.closure_le _).mpr ?_,
    Subgroup.closure_mono (by intro x hx; simp at hx ⊢; tauto), (Subgroup.closure_le _).mpr ?_⟩
  · have hv : sl3V ∈ sl3E := Subgroup.subset_closure (by simp)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Subgroup.subset_closure (by simp),Subgroup.subset_closure (by simp),
      sl3V_sq ▸ sl3E.pow_mem hv 2⟩
  · have hu : sl3U ∈ sl3G := Subgroup.subset_closure (by simp)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Subgroup.subset_closure (by simp),Subgroup.subset_closure (by simp),
      Subgroup.subset_closure (by simp),sl3G.mul_mem
        (sl3G.mul_mem hu (Subgroup.subset_closure (by simp))) (sl3G.inv_mem hu)⟩

end
