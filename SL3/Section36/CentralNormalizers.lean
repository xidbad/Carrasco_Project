import SL3.Section36.SimpleNormalizers

/-! §3.6. 交換子部分群を用いて (J), (K) から (H), (I) を取り出す。 -/
open Subgroup
noncomputable section

theorem sl3NormalizerDerived (K : Subgroup SL3C) :
    normalizer (K : Set SL3C) ≤ normalizer ((⁅K,K⁆ : Subgroup SL3C) : Set SL3C) := by
  intro g hg
  rw [mem_normalizer_iff_map_conj_eq] at hg ⊢
  rw [Subgroup.map_commutator,hg]

theorem sl3DerivedCenter (H : Subgroup SL3C) [IsSimpleGroup H] {x y : SL3C}
    (hx : x ∈ H) (hy : y ∈ H) (ne : y*x ≠ x*y) :
    ⁅H ⊔ sl3Center, H ⊔ sl3Center⁆ = H := by
  have : sl3Center.Normal := by unfold sl3Center; infer_instance
  have le : H ≤ H ⊔ sl3Center := le_sup_left
  have he : ⁅H,H⁆ = H := by
    have n := (normal_subgroupOf_iff_le_normalizer (commutator_le_self H)).mpr
      (le_normalizer.trans (sl3NormalizerDerived H))
    rcases Subgroup.Normal.eq_bot_or_eq_top (⁅H,H⁆.subgroupOf H) with b|t
    · have eq := map_subgroupOf_eq_of_le (commutator_le_self H)
      rw [b,Subgroup.map_bot] at eq
      exact (ne (mem_centralizer_iff.mp
        (commutator_eq_bot_iff_le_centralizer.mp eq.symm hx) y hy)).elim
    exact le_antisymm (commutator_le_self H) (subgroupOf_eq_top.mp t)
  refine le_antisymm (commutator_le.mpr ?_) (he.ge.trans (commutator_mono le le))
  intro a ha b hb
  obtain ⟨u,hu,z,hz,rfl⟩ := mem_sup_of_normal_right.mp ha
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup_of_normal_right.mp hb
  rw [commutatorElement_def,mul_inv_rev,mul_inv_rev,mul_assoc u z,
    ← mem_center_iff.mp hz (v*w),← mul_assoc,← mul_assoc,← mul_assoc u (v*w) z,mul_inv_cancel_right,
    ← mul_assoc,
    mul_assoc (u*v) w,← mem_center_iff.mp hw u⁻¹,← mul_assoc,mul_inv_cancel_right]
  exact H.mul_mem (H.mul_mem (H.mul_mem hu hv) (H.inv_mem hu)) (H.inv_mem hv)

theorem sl3JDerived : ⁅sl3J,sl3J⁆ = sl3H := by
  have := sl3H_simple
  apply sl3DerivedCenter sl3H (x := sl3H1) (y := sl3MinusSwap)
    (subset_closure (by simp)) (subset_closure (by simp))
  intro e
  rw [sl3Hflip] at e
  have b := mul_right_cancel e
  have eq : sl3H1^3 = 1 := mul_right_cancel (b := sl3H1) (by rw [← pow_succ,b,one_mul])
  have d := orderOf_dvd_iff_pow_eq_one.mpr eq
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [orderOf_eq_prime sl3H5 sl3H1_ne] at d
  exact (by decide : ¬ 5 ∣ 3) d

theorem sl3KDerived : ⁅sl3K,sl3K⁆ = sl3I := by
  have := sl3I_simple
  apply sl3DerivedCenter sl3I (x := sl3I1) (y := sl3T)
    (subset_closure (by simp)) (subset_closure (by simp))
  intro e
  rw [sl3Iflip,sq] at e
  exact sl3I1_ne (mul_right_cancel (show sl3I1*sl3I1 = 1*sl3I1 by rw [mul_right_cancel e,one_mul]))

theorem sl3JNormalizer : normalizer (sl3J : Set SL3C) = sl3J := by
  have h := sl3NormalizerDerived sl3J
  rw [sl3JDerived] at h
  exact le_antisymm (h.trans sl3HNormalizer) le_normalizer

theorem sl3KNormalizer : normalizer (sl3K : Set SL3C) = sl3K := by
  have h := sl3NormalizerDerived sl3K
  rw [sl3KDerived] at h
  exact le_antisymm (h.trans sl3INormalizer) le_normalizer

end
