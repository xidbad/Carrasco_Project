import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # §§2.3–2.7　生成行列と有限集合による生成部分群の判定 -/

open MatrixGroups Matrix Complex SpecialLinearGroup

noncomputable section

-- [位数2の巡回群] --

-- SL(2, ℂ) の単位元
def I₂ : SL(2, ℂ) := by
  refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℂ), ?_⟩
  simp

-- -I₂ ∈ SL(2, ℂ)
def minusI₂ : SL(2, ℂ) := by
  refine ⟨(-1 : Matrix (Fin 2) (Fin 2) ℂ), ?_⟩
  simp [det_fin_two]

-- (-I₂)⁻¹ = -I₂
lemma aux : minusI₂⁻¹ = minusI₂ := by
  have h : minusI₂ * minusI₂ = 1 := by
    apply Subtype.ext
    change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * -1 = 1
    simp
  apply inv_eq_iff_mul_eq_one.mpr h

-- 複素指数関数で 1 の標準的な n 乗根を定める。
def ε (n : ℕ) : ℂ := exp (2 * (Real.pi : ℂ) * I / n)  -- ε n = e^(2πi/n)

/-- 巡回群の対角生成元。二面体群では `M (2*n)` を用いる。 -/
def M (n : ℕ) : SL(2, ℂ) := ⟨diagonal ![ε n, (ε n)⁻¹], by simp [ε]⟩

-- n が正なら対角生成元 M の位数は n である。
lemma orderOf_M (n : ℕ) (hn : n ≠ 0) : orderOf (M n) = n := by
  have hroot : IsPrimitiveRoot (ε n) n := Complex.isPrimitiveRoot_exp n hn
  apply (orderOf_eq_iff (Nat.pos_of_ne_zero hn)).2
  constructor
  · apply Subtype.ext
    change (diagonal ![ε n, (ε n)⁻¹]) ^ n = 1
    ext u v
    fin_cases u <;> fin_cases v <;> simp [diagonal_pow, inv_pow, hroot.pow_eq_one]
  · intro k hlt hpos hpow
    have hentry := congrArg (fun g : SL(2, ℂ) => g.val 0 0) hpow
    change (diagonal ![ε n, (ε n)⁻¹] ^ k) 0 0 = 1 at hentry
    have hk : ε n ^ k = 1 := by simpa [diagonal_pow] using hentry
    exact (Nat.not_dvd_of_pos_of_lt hpos hlt) ((hroot.pow_eq_one_iff_dvd k).1 hk)

-- 2. 生成元 j : 四元数の j に相当する行列
def j : SL(2, ℂ) :=
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  ⟨M, by simp [det_fin_two, M]⟩

-- 二項四面体群と二項八面体群に共通する生成行列 B を定める。
def B : SL(2, ℂ) :=
  let M : Matrix (Fin 2) (Fin 2) ℂ := ((1 : ℂ) / 2) • !![(1+I), (1+I); (-1+I), (1-I)]
  ⟨M, by simp [M, det_fin_two]; ring_nf; rw [I_sq]; norm_num⟩

/-- `ε = exp (2πi/n)`, the standard primitive `n`-th root of unity. -/
abbrev epsilon := ε

-- n が正なら標準の n 乗根が原始根であることを示す。
lemma isPrimitiveRoot_epsilon {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (epsilon n) n :=
  Complex.isPrimitiveRoot_exp n hn

-- 生成行列 j の 2 乗が負の単位行列になることを示す。
lemma j_sq : j * j = -1 := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg]
  ext a b; fin_cases a <;> fin_cases b <;> simp [j, Matrix.mul_apply, Fin.sum_univ_two]

/-- 有限集合上の左乗法は単射なので、逆元による左乗法でも閉じる。 -/
lemma closure_subset_of_stable {G : Type*} [Group G] {s t : Set G}
    (ht : t.Finite) (one : 1 ∈ t) (step : ∀ g ∈ s, Set.MapsTo (g * ·) t t) :
    (Subgroup.closure s : Set G) ⊆ t := by
  intro x hx
  refine Subgroup.closure_induction_left (p := fun y _ => y ∈ t) one
    (fun g hg _ _ hy => step g hg hy) ?_ hx
  intro g hg y _ hy
  have bij := (ht.injOn_iff_bijOn_of_mapsTo (step g hg)).mp (mul_right_injective g).injOn
  obtain ⟨z, hz, rfl⟩ := bij.surjOn hy
  simpa using hz

end
