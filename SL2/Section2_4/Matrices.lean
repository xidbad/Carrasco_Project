import Mathlib.GroupTheory.SpecificGroups.Quaternion
import SL2.Common.Generators
import SL2.Section2_1.Quaternions

/-! # §2.4　二項二面体群の生成行列、正規形と位数 -/

open MatrixGroups Matrix Complex SpecialLinearGroup QuaternionGroup DihedralGroup

noncomputable section

variable (n : ℕ) (hn : n ≠ 0)

/-- 対角部分群の生成元。 -/
def A : SL(2, ℂ) := M (2 * n)

-- j と A の k 乗を入れ替えると指数が −k になる。
lemma h₁ (k : ℤ) : j * A n ^ k = A n ^ (-k) * j := by
  have h : SemiconjBy j (A n) (A n)⁻¹ := by
    apply Subtype.ext
    change (j.val * (A n).val) = (A n).val.adjugate * j.val
    have h₀ : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have h₁ : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    ext u v
    fin_cases u <;> fin_cases v <;> simp [A, M, j, h₀, h₁]
  simpa only [inv_zpow, zpow_neg] using (h.zpow_right k).eq

-- j の二乗が A の n 乗に等しいことを示す。
lemma h₂ (hn : n ≠ 0) : j * j = A n ^ n := by
  have h : j * j = minusI₂ := by
    apply Subtype.ext
    change (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; -1, 0] = -1
    ext u v
    fin_cases u <;> fin_cases v <;> norm_num [Matrix.mul_fin_two]
  rw [h]
  apply Subtype.ext
  change -1 = diagonal ![ε (2*n), (ε (2*n))⁻¹] ^ n
  rw [diagonal_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ε, ← exp_nsmul, ← mul_div_assoc] <;>
  rw [← mul_assoc, ← mul_assoc, mul_comm 2, mul_assoc, mul_comm] <;>
  rw [mul_div_assoc, div_self (by simp [hn]), mul_one, exp_pi_mul_I]
  rw [inv_neg_one]

-- j の逆元を A の冪の右に移すと指数の符号が変わる。
lemma h₃ (k : ℤ) : j⁻¹ * A n ^ (-k) = A n ^ k * j⁻¹ := by
  have h := h₁ n k
  apply_fun (λ x => j⁻¹ * x * j⁻¹) at h
  simp [← mul_assoc] at h
  rw [h, zpow_neg]

-- j の逆元を A の n 乗の逆元と j の積で表す。
lemma h₄ (hn : n ≠ 0) : j⁻¹ = (A n ^ n)⁻¹ * j := by
  have h := h₂ n hn
  apply_fun (λ x => x * j⁻¹) at h
  rw [mul_assoc, mul_inv_cancel, mul_one] at h
  nth_rw 2 [h]
  rw [← mul_assoc, inv_mul_cancel, one_mul]

/-- 対角生成元と四元数の単位 j から定める二項二面体群。 -/
def BD4n_subgroup : Subgroup SL(2, ℂ) := Subgroup.closure {A n, j}

-- 二項二面体群の元全体を集合として扱う。
def BD4n : Set (SL(2, ℂ)) := BD4n_subgroup n

-- A の整数冪と、それに右から j を掛けた元の集合を定める。
def binary_dihedral_set : Set (SL(2, ℂ)) :=
  {M | ∃ k : ℤ, M = (A n) ^ k ∨ M = ((A n) ^ k) * j}  -- Subgroup.closure {A n, j} : A n と j によって生成される最小の部分群

-- binary_dihedral_set n が SL(2, ℂ) の部分群であること
def binary_dihedral_subgroup : Subgroup SL(2, ℂ) where
  carrier := binary_dihedral_set n

  one_mem' := by
    rw [binary_dihedral_set, Set.mem_ofPred_eq]
    use 0; left
    rw [zpow_zero]

  mul_mem' := by
    rintro M N ⟨k, (hMA | hMB)⟩ ⟨l, (hNA | hNB)⟩
    · use k + l; left
      rw [hMA, hNA]
      rw [zpow_add]
    · use k + l; right
      rw [hMA, hNB]
      rw [← mul_assoc, zpow_add]
    · use k - l; right
      rw [hMB, hNA]
      rw [mul_assoc, h₁, ← mul_assoc, zpow_neg, ← zpow_sub]
    · use k - l + n; left
      rw [hMB, hNB]
      rw [mul_assoc, ← mul_assoc j, h₁, mul_assoc, h₂ n hn, ← mul_assoc, zpow_neg, ← zpow_sub, zpow_add, zpow_natCast]

  inv_mem' := by
    rintro M ⟨k, (hMA | hMB)⟩
    · use -k; left
      rw [hMA, zpow_neg]
    · use k - n; right
      rw [hMB, _root_.mul_inv_rev, ← zpow_neg, h₃, h₄ n hn, ← mul_assoc, mul_left_inj]
      rw [zpow_sub, zpow_natCast]

/-- 各元は `A n` の整数べきか、そのべきに右から `j` を掛けたものになる。 -/
theorem binary_dihedral_mem (hn : 0 < n) :
    BD4n n = {g | ∃ k : ℤ, g = A n ^ k ∨ g = A n ^ k * j} := by
  let H := Subgroup.closure {A n, j}
  have hA : A n ∈ H := Subgroup.subset_closure (by simp)
  have hj : j ∈ H := Subgroup.subset_closure (by simp)
  apply Set.Subset.antisymm
  · change H ≤ binary_dihedral_subgroup n hn.ne'
    apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact ⟨1, Or.inl (zpow_one _).symm⟩
    · obtain rfl := Set.mem_singleton_iff.mp hg
      exact ⟨0, Or.inr (by simp)⟩
  · rintro g ⟨k, rfl | rfl⟩
    · exact H.zpow_mem hA k
    · exact H.mul_mem (H.zpow_mem hA k) hj

/-- 対角行列の整数べきから、反対角行列 `j` は得られない。 -/
lemma j_not_mem_rotations (hn : 0 < n) : j ∉ Subgroup.zpowers (A n) := by
  have horder : orderOf (A n) = 2 * n := orderOf_M (2 * n) (by omega)
  have hfinite : IsOfFinOrder (A n) := orderOf_pos_iff.mp (by rw [horder]; omega)
  intro hj
  obtain ⟨k, hk⟩ := hfinite.mem_powers_iff_mem_zpowers.mpr hj
  have he := congrArg (fun g : SL(2, ℂ) => g.val 0 1) hk
  change (diagonal ![ε (2*n), (ε (2*n))⁻¹] ^ k) 0 1 = 1 at he
  simp [diagonal_pow] at he

/-- 巡回部分群とその右剰余類がそれぞれ `2 * n` 個の元を持つ。 -/
theorem binary_dihedral_order (hn : 0 < n) : Nat.card (BD4n n) = 4 * n := by
  let H := Subgroup.zpowers (A n)
  let S : Set (SL(2, ℂ)) := H
  have hcard : S.ncard = 2 * n := (Nat.card_zpowers (A n)).trans (orderOf_M (2 * n) (by omega))
  have hfinite : S.Finite := Set.finite_of_ncard_pos (by rw [hcard]; omega)
  have hdisj : Disjoint S ((· * j) '' S) := by
    apply Set.disjoint_left.mpr
    rintro _ hprod ⟨g, hg, rfl⟩
    have : j ∈ H := by simpa using H.mul_mem (H.inv_mem hg) hprod
    exact j_not_mem_rotations n hn this
  have hunion : BD4n n = S ∪ (· * j) '' S := by
    rw [binary_dihedral_mem n hn]
    ext g
    constructor
    · rintro ⟨k, rfl | rfl⟩
      · exact Or.inl (Subgroup.zpow_mem_zpowers _ k)
      · exact Or.inr ⟨_, Subgroup.zpow_mem_zpowers _ k, rfl⟩
    · rintro (hg | ⟨a, ha, rfl⟩)
      · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
        exact ⟨k, Or.inl hk.symm⟩
      · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
        exact ⟨k, Or.inr rfl⟩
  rw [Nat.card_coe_set_eq, hunion, Set.ncard_union_eq hdisj hfinite (hfinite.image _),
    Set.ncard_image_of_injective S (mul_left_injective j), hcard]
  omega

end
