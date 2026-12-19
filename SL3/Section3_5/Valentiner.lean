import SL3.Section3_5.ValentinerRelations

/-! §3.5.3. L は J の六つの剰余類に分かれる。 -/
open Subgroup
noncomputable section

-- L は中心の生成元 Z を含む。
theorem sl3Z_mem_L : sl3Z ∈ sl3L := by
  have h : sl3H ≤ sl3L := le_sup_left
  have a := h (show sl3H1 ∈ sl3H from subset_closure (by simp))
  have b := h (show sl3H3 ∈ sl3H from subset_closure (by simp))
  have w : sl3W ∈ sl3L := by
    have l : Subgroup.closure ({sl3W} : Set SL3C) ≤ sl3L := le_sup_right
    exact l (subset_closure (by simp))
  have u := sl3L.mul_mem (sl3L.mul_mem w (sl3L.pow_mem a 1)) b
  rw [sl3WB1] at u
  exact (sl3L.mul_mem_cancel_right (sl3L.pow_mem a 2)).mp
    ((sl3L.mul_mem_cancel_right b).mp
      ((sl3L.mul_mem_cancel_right (sl3L.pow_mem a 4)).mp
        ((sl3L.mul_mem_cancel_right (sl3L.mul_mem w (sl3L.pow_mem a 2))).mp u)))

-- 生成元 W は J に属さない。
theorem sl3W_not_J : sl3W ∉ sl3J := by
  intro w
  have h := (sl3AdjoinCenter _ sl3Z_not_H).2.1 _ w
  rw [pow_succ,sl3W2,one_mul] at h
  have le : sl3L ≤ sl3H := sup_le le_rfl ((Subgroup.closure_le _).mpr
    (Set.singleton_subset_iff.mpr h))
  exact sl3Z_not_H (le sl3Z_mem_L)

-- L を J の6個の剰余類に分け、J の外の元を k W H₁ⁱ の形で表す。
theorem sl3Lcosets : Nat.card sl3L = Nat.card sl3J * (5+1) ∧
    ∀ g ∈ sl3L, g ∈ sl3J ∨ ∃ k ∈ sl3J, ∃ i < 5, g = k*(sl3W*sl3H1^i) := by
  have := sl3FiniteCard sl3J_card (by decide)
  have hj : sl3H ≤ sl3J := le_sup_left
  have x : sl3H1 ∈ sl3J := hj (subset_closure (by simp))
  have y : sl3MinusSwap ∈ sl3J := hj (subset_closure (by simp))
  have b : sl3H3 ∈ sl3J := hj (subset_closure (by simp))
  have z : sl3Z ∈ sl3J := (show sl3Center ≤ sl3J from le_sup_right) sl3Z_center
  have le : sl3J ≤ sl3L := by
    rw [sl3J,sl3CenterGen]
    exact sup_le le_sup_left (zpowers_le.mpr sl3Z_mem_L)
  have gen : sl3L = Subgroup.closure (insert sl3W ({sl3H1,sl3MinusSwap,sl3H3} : Set SL3C)) := by
    rw [sl3L,sl3H,← Subgroup.closure_union]
    congr 1; ext g; simp
  have swap : ∀ i < 5, 0 < i → ∃ k ∈ sl3J, ∃ j < 5, sl3W*sl3H1^i*sl3W = k*(sl3W*sl3H1^j) := by
    intro i hi pos
    interval_cases i
    · exact ⟨_,sl3J.pow_mem x 4,4,by decide,sl3Wswap1⟩
    · exact ⟨_,sl3J.mul_mem (sl3J.pow_mem x 2) (sl3J.pow_mem y 1),2,by decide,sl3Wswap2⟩
    · exact ⟨_,sl3J.mul_mem (sl3J.pow_mem x 3) (sl3J.pow_mem y 1),3,by decide,sl3Wswap3⟩
    · exact ⟨_,sl3J.pow_mem x 1,1,by decide,sl3Wswap4⟩
  have move : ∀ g ∈ ({sl3H1,sl3MinusSwap,sl3H3} : Set SL3C), sl3Move sl3J sl3H1 sl3W g 5 := by
    simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
    refine ⟨sl3MoveCycle sl3H5,sl3MoveFlip sl3H5 y sl3Hreverse (b := 1) (by rw [pow_one,sl3WQ]),?_⟩
    intro i hi
    interval_cases i
    · exact ⟨_,sl3J.mul_mem y b,0,by decide,sl3WB0⟩
    · exact ⟨_,sl3J.mul_mem (sl3J.mul_mem (sl3J.mul_mem z (sl3J.pow_mem x 2)) b)
        (sl3J.pow_mem x 4),2,by decide,sl3WB1⟩
    · exact ⟨_,sl3J.mul_mem (sl3J.mul_mem (sl3J.mul_mem (sl3J.pow_mem z 2) (sl3J.pow_mem x 1)) b)
        (sl3J.pow_mem x 3),1,by decide,sl3WB2⟩
    · exact ⟨_,sl3J.mul_mem (sl3J.mul_mem (sl3J.mul_mem (sl3J.pow_mem z 2) (sl3J.pow_mem x 4)) b)
        (sl3J.pow_mem x 2),4,by decide,sl3WB3⟩
    · exact ⟨_,sl3J.mul_mem (sl3J.mul_mem (sl3J.mul_mem z (sl3J.pow_mem x 3)) b)
        (sl3J.pow_mem x 1),3,by decide,sl3WB4⟩
  exact sl3Cosets (by decide : 0 < 5) gen (fun _ hg => hj (subset_closure hg))
    le x sl3W_not_J sl3W2 move swap

-- L の位数は 1080 である。
theorem sl3L_card : Nat.card sl3L = 1080 := by rw [sl3Lcosets.1,sl3J_card]

end
