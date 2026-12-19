import SL2.«Section2.5».Matrices

/-! # §2.6　二項四面体群の剰余類による二項八面体群の位数計算 -/

open MatrixGroups Matrix Complex SpecialLinearGroup Equiv

noncomputable section

-- 八面体群特有の生成元 (1+i)/√2 に相当する行列
def C : SL(2, ℂ) :=
  let M : Matrix (Fin 2) (Fin 2) ℂ := ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • !![(1 + I), 0; 0, (1 - I)]
  ⟨M, by simp [M]; ring_nf; rw [I_sq]; norm_num; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩

/-- 二項八面体群を生成行列から定める。 -/
def BO48_subgroup : Subgroup SL(2, ℂ) := Subgroup.closure {j, B, C}

-- 二項八面体群 BO48_subgroup の元全体を集合として表す。
def BO48 : Set SL(2, ℂ) := BO48_subgroup

-- C の 2 乗が二項四面体群の生成元 i に等しいことを示す。
lemma C_sq : C * C = i := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [C, i, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> rw [I_sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)] <;> norm_num <;> ring

-- C による共役で j が i j に移ることを C j = (i j) C の形で示す。
lemma C_j : C * j = (i * j) * C := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [C, i, j, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, div_eq_mul_inv]

-- B C B = i C を示し、C による B の共役を B⁻¹ i と表せるようにする。
lemma B_C_B : B * C * B = i * C := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [B, C, i, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, div_eq_mul_inv] <;> ring_nf
  trivial

-- 四面体群の左上成分の実部は 0, ±1, ±1/2 のいずれかである。
lemma C_outside : C ∉ BT24 := by
  have hc : (C.val 0 0).re ^ 2 = 1 / 2 := by
    norm_num [C, div_eq_mul_inv, inv_pow, mul_pow, Real.sq_sqrt]
  have exclude (x y : SL(2, ℂ)) (hx : x ∈ Q8) (hy : y ∈ ({1, B, B * B} : Set SL(2, ℂ))) :
      x * y ≠ C := by
    intro he
    rw [← he] at hc
    simp only [Q8, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl <;>
      simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg] at hc <;>
      norm_num [i, j, B, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] at hc
  rw [tetrahedral_cosets]
  rintro ((h | ⟨x, hx, he⟩) | ⟨_, ⟨x, hx, rfl⟩, he⟩)
  · exact exclude C 1 h (by simp) (mul_one C)
  · exact exclude x B hx (by simp) he
  · exact exclude x (B * B) hx (by simp) ((mul_assoc _ _ _).symm.trans he)

/-- C による共役は二項四面体群を保つ。 -/
lemma C_normalizes {x : SL(2, ℂ)} (hx : x ∈ BT24) :
    ∃ y ∈ BT24, C * x = y * C := by
  have hi : i ∈ BT24_subgroup := Subgroup.subset_closure (by simp)
  have hj : j ∈ BT24_subgroup := Subgroup.subset_closure (by simp)
  have hB : B ∈ BT24_subgroup := Subgroup.subset_closure (by simp)
  refine Subgroup.closure_induction
    (p := fun g _ => ∃ y ∈ BT24, C * g = y * C) ?_ ?_ ?_ ?_ hx
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨i, hi, by rw [← C_sq, mul_assoc]⟩
    · exact ⟨i * j, BT24_subgroup.mul_mem hi hj, C_j⟩
    · refine ⟨B⁻¹ * i, BT24_subgroup.mul_mem (BT24_subgroup.inv_mem hB) hi, ?_⟩
      rw [mul_assoc, ← B_C_B, mul_assoc B C, inv_mul_cancel_left]
  · exact ⟨1, BT24_subgroup.one_mem, by simp⟩
  · rintro a b _ _ ⟨u, hu, ha⟩ ⟨v, hv, hb⟩
    exact ⟨u * v, BT24_subgroup.mul_mem hu hv, by rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]⟩
  · rintro a _ ⟨u, hu, ha⟩
    refine ⟨u⁻¹, BT24_subgroup.inv_mem hu, ?_⟩
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← ha, mul_inv_cancel_right]

/-- 二項八面体群は二項四面体群とその右剰余類の和集合である。 -/
lemma octahedral_cosets (hf : BT24.Finite) :
    BO48 = BT24 ∪ (· * C) '' BT24 := by
  apply Set.Subset.antisymm
  · apply closure_subset_of_stable (hf.union (hf.image _)) (Or.inl BT24_subgroup.one_mem)
    intro g hg x hx
    have step (h : g ∈ BT24_subgroup) : g * x ∈ BT24 ∪ (· * C) '' BT24 := by
      rcases hx with hx | ⟨a, ha, rfl⟩
      · exact Or.inl (BT24_subgroup.mul_mem h hx)
      · exact Or.inr ⟨_, BT24_subgroup.mul_mem h ha, mul_assoc _ _ _⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact step (Subgroup.subset_closure (by simp))
    · exact step (Subgroup.subset_closure (by simp))
    · rcases hx with hx | ⟨a, ha, rfl⟩
      · obtain ⟨y, hy, he⟩ := C_normalizes hx
        exact Or.inr ⟨y, hy, he.symm⟩
      · obtain ⟨y, hy, he⟩ := C_normalizes ha
        change C * (a * C) ∈ _
        rw [← mul_assoc, he, mul_assoc, C_sq]
        exact Or.inl (BT24_subgroup.mul_mem hy (Subgroup.subset_closure (by simp)))
  · have hC : C ∈ BO48_subgroup := Subgroup.subset_closure (by simp)
    have hT : BT24_subgroup ≤ BO48_subgroup := by
      apply (Subgroup.closure_le _).mpr
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · rw [← C_sq]
        exact BO48_subgroup.mul_mem hC hC
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact hT hx
    · exact BO48_subgroup.mul_mem (hT ha) hC

-- 互いに素な BT24 と BT24 C の元を数え、二項八面体群の位数が 48 であることを示す。
theorem binary_octahedral_order : Nat.card BO48 = 48 := by
  have ht : BT24.ncard = 24 := binary_tetrahedral_order
  have hf := Set.finite_of_ncard_pos (s := BT24) (by rw [ht]; decide)
  have hd : Disjoint BT24 ((· * C) '' BT24) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨a, ha, rfl⟩
    apply C_outside
    change C ∈ BT24_subgroup
    simpa using BT24_subgroup.mul_mem (BT24_subgroup.inv_mem ha) hx
  rw [Nat.card_coe_set_eq, octahedral_cosets hf, Set.ncard_union_eq hd hf (hf.image _),
    Set.ncard_image_of_injective _ (mul_left_injective C), ht]

end
