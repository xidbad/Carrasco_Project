import SL2.Subgroups.Generators

/-! Carrasco §2.5. 二項四面体群の生成行列と部分群。 -/

open MatrixGroups Matrix Complex SpecialLinearGroup

noncomputable section

def i : SL(2, ℂ) := ⟨!![I, 0; 0, -I], by simp⟩  -- 四元数のi

/-- 二項四面体群を生成行列から定める。 -/
def BT24_subgroup : Subgroup SL(2, ℂ) := Subgroup.closure {i, j, B}

def BT24 : Set SL(2, ℂ) := BT24_subgroup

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

def Q8 : Set SL(2, ℂ) := {1, -1, i, -i, j, -j, i * j, -(i * j)}

lemma Q8_card : Q8.ncard = 8 := by
  unfold Q8
  repeat' rw [Set.ncard_insert_of_notMem]
  all_goals try simp only [Set.mem_insert_iff, Set.mem_singleton_iff, SpecialLinearGroup.ext_iff,
    SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_mul]
  all_goals norm_num [Fin.forall_fin_two, i, j,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.ext_iff]

lemma B_outside : B ∉ Q8 := by
  simp only [Q8, Set.mem_insert_iff, Set.mem_singleton_iff, SpecialLinearGroup.ext_iff,
    SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_mul]
  norm_num [Fin.forall_fin_two, B, i, j,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.ext_iff, div_eq_mul_inv]

lemma i_sq : i * i = -1 := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg]
  ext a b; fin_cases a <;> fin_cases b <;> simp [i, Matrix.mul_apply, Fin.sum_univ_two]

lemma j_sq : j * j = -1 := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg]
  ext a b; fin_cases a <;> fin_cases b <;> simp [j, Matrix.mul_apply, Fin.sum_univ_two]

lemma ji : j * i = -(i * j) := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg]
  ext a b; fin_cases a <;> fin_cases b <;> simp [i, j, Matrix.mul_apply, Fin.sum_univ_two]

lemma B_i : B * i = j * B := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul]
  ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [i, j, B, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, div_eq_mul_inv]

lemma B_j : B * j = (i * j) * B := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul]
  ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [i, j, B, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, div_eq_mul_inv]

lemma B_cube : B * B * B = -1 := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg]
  ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [B, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, div_eq_mul_inv]

def Q : Subgroup SL(2, ℂ) := Subgroup.closure {i, j}

lemma Q_eq : (Q : Set SL(2, ℂ)) = Q8 := by
  apply Set.Subset.antisymm
  · apply closure_subset_of_stable (Set.finite_of_ncard_pos (by rw [Q8_card]; decide))
      (by simp [Q8])
    intro g hg x hx
    have hi : i * (i * j) = -j := by rw [← mul_assoc, i_sq, neg_one_mul]
    have hj : j * (i * j) = i := by
      rw [← mul_assoc, ji, neg_mul, mul_assoc, j_sq, mul_neg_one, neg_neg]
    simp only [Q8, Set.mem_insert_iff, Set.mem_singleton_iff] at hg hx
    rcases hg with rfl | rfl <;>
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Q8, hi, hj, i_sq, j_sq, ji]
  · have hi : i ∈ Q := Subgroup.subset_closure (by simp)
    have hj : j ∈ Q := Subgroup.subset_closure (by simp)
    have hn : (-1 : SL(2, ℂ)) ∈ Q := i_sq ▸ Q.mul_mem hi hi
    have neg {x : SL(2, ℂ)} (hx : x ∈ Q) : -x ∈ Q := by simpa using Q.mul_mem hn hx
    intro x hx
    simp only [Q8, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Q.one_mem, hn, hi, neg hi, hj, neg hj, Q.mul_mem hi hj, neg (Q.mul_mem hi hj)]

lemma B_normalizes {x : SL(2, ℂ)} (hx : x ∈ Q) : ∃ y ∈ Q, B * x = y * B := by
  have hk : B * (i * j) = i * B := by
    rw [← mul_assoc, B_i, mul_assoc, B_j, ← mul_assoc, ← mul_assoc j i, ji,
      neg_mul, mul_assoc i, j_sq, mul_neg_one, neg_neg]
  change x ∈ (Q : Set SL(2, ℂ)) at hx
  rw [Q_eq] at hx
  simp only [Q8, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [← SetLike.mem_coe, Q_eq, Q8, B_i, B_j, hk, neg_mul]

lemma B_cube_mem : B * B * B ∈ Q := by
  rw [B_cube, ← SetLike.mem_coe, Q_eq]
  simp [Q8]

/-- 四元数群の三つの右剰余類で生成群を表す。 -/
lemma tetrahedral_cosets :
    BT24 = Q8 ∪ (· * B) '' Q8 ∪ (· * B) '' ((· * B) '' Q8) := by
  rw [← Q_eq]
  have hf : (Q : Set SL(2, ℂ)).Finite := by rw [Q_eq]; unfold Q8; exact Set.toFinite _
  apply Set.Subset.antisymm
  · apply closure_subset_of_stable
      ((hf.union (hf.image _)).union ((hf.image _).image _)) (Or.inl (Or.inl Q.one_mem))
    intro g hg x hx
    have step (hgQ : g ∈ Q) :
        g * x ∈ (Q : Set SL(2, ℂ)) ∪ (· * B) '' (Q : Set SL(2, ℂ)) ∪ (· * B) '' ((· * B) '' (Q : Set SL(2, ℂ))) := by
      rcases hx with (hx | ⟨a, ha, rfl⟩) | ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      · exact Or.inl (Or.inl (Q.mul_mem hgQ hx))
      · exact Or.inl (Or.inr ⟨_, Q.mul_mem hgQ ha, mul_assoc _ _ _⟩)
      · exact Or.inr ⟨_, ⟨_, Q.mul_mem hgQ ha, rfl⟩, by simp [mul_assoc]⟩
    rcases Set.mem_insert_iff.mp hg with hi | hg
    · exact step (Subgroup.subset_closure (by simp [hi]))
    rcases Set.mem_insert_iff.mp hg with hj | hg
    · exact step (Subgroup.subset_closure (by simp [hj]))
    obtain rfl := Set.mem_singleton_iff.mp hg
    rcases hx with (hx | ⟨a, ha, rfl⟩) | ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    · obtain ⟨y, hy, h⟩ := B_normalizes hx
      exact Or.inl (Or.inr ⟨y, hy, h.symm⟩)
    · obtain ⟨y, hy, h⟩ := B_normalizes ha
      exact Or.inr ⟨_, ⟨y, hy, rfl⟩, by simp only [← mul_assoc, h]⟩
    · obtain ⟨y, hy, h⟩ := B_normalizes ha
      apply Or.inl
      apply Or.inl
      simp only [← mul_assoc B, h]
      simpa only [SetLike.mem_coe, mul_assoc] using Q.mul_mem hy B_cube_mem
  · have hQ : Q ≤ BT24_subgroup := by
      apply Subgroup.closure_mono
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      simp
    have hB : B ∈ BT24_subgroup := Subgroup.subset_closure (by simp)
    rintro x ((hx | ⟨a, ha, rfl⟩) | ⟨_, ⟨a, ha, rfl⟩, rfl⟩)
    · exact hQ hx
    · exact BT24_subgroup.mul_mem (hQ ha) hB
    · exact BT24_subgroup.mul_mem (BT24_subgroup.mul_mem (hQ ha) hB) hB

/-- 四元数群の三つの右剰余類は互いに素で、各々が8元を持つ。 -/
theorem binary_tetrahedral_order : Nat.card BT24 = 24 := by
  have hB : B ∉ Q := by rw [← SetLike.mem_coe, Q_eq]; exact B_outside
  have hB₂ : B * B ∉ Q := by
    intro h
    exact hB (by simpa only [inv_mul_cancel_left] using Q.mul_mem (Q.inv_mem h) B_cube_mem)
  have h₁ : Disjoint Q8 ((· * B) '' Q8) := by
    rw [← Q_eq]
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨a, ha, rfl⟩
    exact hB (by simpa using Q.mul_mem (Q.inv_mem ha) hx)
  have h₂ : Disjoint (Q8 ∪ (· * B) '' Q8) ((· * B) '' ((· * B) '' Q8)) := by
    rw [← Q_eq]
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rcases hx with hx | ⟨b, hb, h⟩
    · simp only [mul_assoc] at hx
      exact hB₂ (by simpa using Q.mul_mem (Q.inv_mem ha) hx)
    · have hab := mul_right_cancel h
      rw [hab] at hb
      exact hB (by simpa using Q.mul_mem (Q.inv_mem ha) hb)
  have hf : Q8.Finite := Set.finite_of_ncard_pos (by rw [Q8_card]; decide)
  rw [Nat.card_coe_set_eq, tetrahedral_cosets,
    Set.ncard_union_eq h₂ (hf.union (hf.image _)) ((hf.image _).image _),
    Set.ncard_union_eq h₁ hf (hf.image _),
    Set.ncard_image_of_injective _ (mul_left_injective B),
    Set.ncard_image_of_injective _ (mul_left_injective B),
    Set.ncard_image_of_injective _ (mul_left_injective B), Q8_card]

end
