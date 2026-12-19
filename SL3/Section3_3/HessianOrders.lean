import Mathlib.Tactic.IntervalCases
import SL3.Common.Extensions
import SL3.Section3_3.HessianRelations

/-! pp.39–44. C' と D' を復元し、各段階で増える剰余類を数える。 -/
open Subgroup
noncomputable section

-- 生成元 T と S は可換でない。
theorem sl3NotComm : sl3T * sl3S ≠ sl3S * sl3T := by
  rw [sl3RelTS, mul_assoc]
  intro e
  exact sl3Z_ne (mul_right_cancel (e.trans (one_mul _).symm))

-- SL(3, ℂ) の中心は Z で生成される巡回群である。
theorem sl3CenterGen : sl3Center = zpowers sl3Z := by
  have := sl3FiniteCard sl3Center_card (by decide)
  symm
  apply eq_of_le_of_card_ge (zpowers_le.mpr sl3Z_center)
  rw [Nat.card_zpowers,orderOf_eq_prime sl3RelZ3 sl3Z_ne,sl3Center_card]

-- Z と S が生成する対角部分群 A′ を定める。
def sl3A' := closure ({sl3Z,sl3S} : Set SL3C)

-- 中心に S を加えると指数3の拡大 A′ が得られる。
theorem sl3ZA : sl3Step sl3Center sl3A' sl3S 3 := by
  apply sl3Extension
  · rw [sl3CenterGen,zpowers_eq_closure,zpowers_eq_closure,← Subgroup.closure_union]; rfl
  · rw [mem_normalizer_iff]; intro x
    exact ⟨fun hx => (inferInstance : (center SL3C).Normal).conj_mem x hx sl3S,
      fun hx => by simpa [mul_assoc,sl3Center] using (inferInstance : (center SL3C).Normal).conj_mem _ hx sl3S⁻¹⟩
  · rw [sl3RelS3]; exact one_mem _
  · intro h; exact sl3NotComm (mem_center_iff.mp h sl3T)

-- A′ の位数は 9 である。
theorem sl3A_card : Nat.card sl3A' = 9 := by rw [sl3ZA.1,sl3Center_card]

-- A′ の各元は S と可換である。
theorem sl3A_comm {x : SL3C} (h : x ∈ sl3A') : x * sl3S = sl3S * x := by
  obtain ⟨i,_,k,hk,rfl⟩ := sl3ZA.2.2 _ h
  rw [mul_assoc,(Commute.refl sl3S).pow_left i |>.eq,← mul_assoc,← mem_center_iff.mp hk sl3S,mul_assoc]

-- A′ の各元の三乗は単位元である。
theorem sl3A_cube {x : SL3C} (h : x ∈ sl3A') : x^3 = 1 := by
  obtain ⟨i,_,k,hk,rfl⟩ := sl3ZA.2.2 _ h
  have ck : Commute k (sl3S^i) := (mem_center_iff.mp hk _).symm
  have km : k^3 = 1 := by
    rw [sl3CenterGen] at hk
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers hk).trans (orderOf_dvd_iff_pow_eq_one.mpr sl3RelZ3))
  rw [ck.mul_pow,km,← pow_mul,mul_comm i,pow_mul,sl3RelS3,one_pow,one_mul]

-- C′ は A′ と T の生成する部分群である。
theorem sl3C_gen : sl3C' = sl3A' ⊔ zpowers sl3T := by
  have s : sl3S ∈ sl3C' := subset_closure (by simp)
  have t : sl3T ∈ sl3C' := subset_closure (by simp)
  have z : sl3Z ∈ sl3C' := by
    have m := sl3C'.mul_mem t s
    rw [sl3RelTS] at m
    exact (sl3C'.mul_mem_cancel_right s).mp ((sl3C'.mul_mem_cancel_right t).mp m)
  rw [sl3A',zpowers_eq_closure,← Subgroup.closure_union]
  apply le_antisymm
  · apply Subgroup.closure_mono
    intro x hx; simp at hx ⊢; tauto
  · exact (Subgroup.closure_le _).mpr (by simp [Set.insert_subset_iff,Set.singleton_subset_iff,s,t,z])

-- A′ に T を加えると指数3の拡大 C′ が得られる。
theorem sl3AC : sl3Step sl3A' sl3C' sl3T 3 := by
  have : Finite (Subgroup.closure ({sl3Z,sl3S} : Set SL3C)) := sl3FiniteCard sl3A_card (by decide)
  apply sl3Extension sl3C_gen
  · apply sl3NormalizesClosure
    have z : sl3Z ∈ sl3A' := subset_closure (by simp)
    have s : sl3S ∈ sl3A' := subset_closure (by simp)
    rintro y (rfl|hy)
    · rw [mem_center_iff.mp sl3Z_center,mul_inv_cancel_right]; exact z
    · change y = sl3S at hy
      rw [hy,sl3RelTS,mul_inv_cancel_right]
      exact sl3A'.mul_mem z s
  · rw [sl3RelT3]; exact one_mem _
  · exact fun h => sl3NotComm (sl3A_comm h)

-- C′ の位数は 27 である。
theorem sl3C_card : Nat.card sl3C' = 27 := by rw [sl3AC.1,sl3A_card]

-- 符号付き交換行列 Q は C′ に属さない。
theorem sl3Q_not_C : sl3MinusSwap ∉ sl3C' := by
  intro h
  have m := sl3A_cube (sl3AC.2.1 _ h)
  rw [← pow_mul,show 3*3 = 2*4+1 by decide,pow_succ,pow_mul,sl3RelQ2,one_pow,one_mul] at m
  have e := congrArg (fun a : SL3C => a.val 0 0) m
  norm_num [sl3MinusSwap,sl3Q] at e

-- C′ に Q を加えると指数2の拡大 D′ が得られる。
theorem sl3CD : sl3Step sl3C' sl3D' sl3MinusSwap 2 := by
  have : Finite (Subgroup.closure ({sl3S,sl3T} : Set SL3C)) :=
    sl3FiniteCard sl3C_card (by decide)
  apply sl3Extension _ _ _ sl3Q_not_C
  · rw [sl3C',zpowers_eq_closure,← Subgroup.closure_union,sl3D']
    congr 1; ext x; simp; tauto
  · apply sl3NormalizesClosure
    simp only [Set.forall_mem_insert,Set.forall_mem_singleton,sl3RelQS,sl3RelQT,mul_inv_cancel_right]
    exact ⟨sl3C'.pow_mem (subset_closure (by simp)) _,sl3C'.pow_mem (subset_closure (by simp)) _⟩
  · rw [sl3RelQ2]; exact one_mem _

-- D′ の位数は 54 である。
theorem sl3D_card : Nat.card sl3D' = 54 := by rw [sl3CD.1,sl3C_card]

-- D′ に V を加えると指数2の拡大 E が得られる。
theorem sl3DE : sl3Step sl3D' sl3E sl3V 2 := by
  have : Finite (Subgroup.closure ({sl3S,sl3T,sl3MinusSwap} : Set SL3C)) :=
    sl3FiniteCard sl3D_card (by decide)
  have q : sl3MinusSwap ∈ sl3D' := subset_closure (by simp)
  apply sl3Extension
  · apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
      have le : sl3D' ≤ sl3D' ⊔ zpowers sl3V := le_sup_left
      exact ⟨le (subset_closure (by simp)),le (subset_closure (by simp)),zpowers_le.mp le_sup_right⟩
    · exact sup_le sl3HessianChain.2.1 (zpowers_le.mpr (subset_closure (by simp)))
  · apply sl3NormalizesClosure
    simp only [Set.forall_mem_insert,Set.forall_mem_singleton,sl3RelVS,sl3RelVT,mul_inv_cancel_right]
    have e : sl3V * sl3MinusSwap * sl3V⁻¹ = sl3MinusSwap := by
      rw [← sl3V_sq,← pow_succ',pow_succ,mul_inv_cancel_right]
    rw [e]
    exact ⟨subset_closure (by simp),sl3D'.pow_mem (subset_closure (by simp)) _,q⟩
  · rwa [sl3V_sq]
  · intro h
    exact sl3Q_not_C (sl3V_sq ▸ sl3CD.2.1 _ h)

-- E の位数は 108 である。
theorem sl3E_card : Nat.card sl3E = 108 := by rw [sl3DE.1,sl3D_card]

-- D′ の全元は対角部分群 A′ を正規化する。
theorem sl3D_normalizes_A : sl3D' ≤ normalizer (sl3A' : Set SL3C) := by
  have : Finite (Subgroup.closure ({sl3Z,sl3S} : Set SL3C)) :=
    sl3FiniteCard sl3A_card (by decide)
  apply (Subgroup.closure_le _).mpr
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
  have z : sl3Z ∈ sl3A' := subset_closure (by simp)
  have s : sl3S ∈ sl3A' := subset_closure (by simp)
  refine ⟨le_normalizer s,?_,?_⟩
  · apply sl3NormalizesClosure
    simp only [Set.forall_mem_insert,Set.forall_mem_singleton,sl3RelTS,
      mem_center_iff.mp sl3Z_center sl3T,mul_inv_cancel_right]
    exact ⟨z,sl3A'.mul_mem z s⟩
  · apply sl3NormalizesClosure
    simp only [Set.forall_mem_insert,Set.forall_mem_singleton,sl3RelQS,
      mem_center_iff.mp sl3Z_center sl3MinusSwap,mul_inv_cancel_right]
    exact ⟨z,sl3A'.pow_mem s _⟩

-- 生成元 P は E に属さない。
theorem sl3P_not_E : sl3P ∉ sl3E := by
  intro hp
  have s : sl3S ∈ sl3A' := subset_closure (by simp)
  have z : sl3Z ∈ sl3A' := subset_closure (by simp)
  have t : sl3T ∉ sl3A' := fun h => sl3NotComm (sl3A_comm h)
  obtain ⟨i,hi,d,hd,eq⟩ := sl3DE.2.2 _ hp
  interval_cases i
  · simp at eq
    have p : sl3P ∈ sl3D' := eq.symm ▸ hd
    have m := (mem_normalizer_iff.mp (sl3D_normalizes_A p) sl3S).mp s
    rw [sl3RelPS,mul_inv_cancel_right] at m
    exact t ((sl3A'.mul_mem_cancel_left (sl3A'.pow_mem s 2)).mp m)
  · rw [pow_one] at eq
    have pv : sl3P * sl3V ∈ sl3D' := by
      rw [eq,mul_assoc,← sq,sl3V_sq]
      exact sl3D'.mul_mem hd (subset_closure (by simp))
    have m := (mem_normalizer_iff.mp (sl3D_normalizes_A pv) sl3S).mp s
    rw [mul_assoc sl3P sl3V sl3S,sl3RelVS,← mul_assoc,sl3RelPT,
      mul_assoc _ sl3P sl3V,mul_inv_cancel_right] at m
    exact t ((sl3A'.mul_mem_cancel_left (sl3A'.mul_mem (sl3A'.pow_mem z 2) s)).mp m)

-- 中心の生成元 Z は C′ に属する。
theorem sl3Z_mem_C : sl3Z ∈ sl3C' := by
  have le : sl3A' ≤ sl3C' := by rw [sl3C_gen]; exact le_sup_left
  exact le (subset_closure (by simp))

-- E に P を加えると指数2の拡大 F が得られる。
theorem sl3EF : sl3Step sl3E sl3F sl3P 2 := by
  have : Finite (Subgroup.closure ({sl3S,sl3T,sl3V} : Set SL3C)) :=
    sl3FiniteCard sl3E_card (by decide)
  have s : sl3S ∈ sl3E := subset_closure (by simp)
  have t : sl3T ∈ sl3E := subset_closure (by simp)
  have v : sl3V ∈ sl3E := subset_closure (by simp)
  have q : sl3MinusSwap ∈ sl3E := sl3V_sq ▸ sl3E.pow_mem v 2
  have z := sl3E.pow_mem (sl3HessianChain.2.1 (sl3HessianChain.1 sl3Z_mem_C)) 2
  apply sl3Extension _ _ _ sl3P_not_E
  · rw [sl3E,zpowers_eq_closure,← Subgroup.closure_union,sl3F]
    congr 1; ext x; simp; tauto
  · apply sl3NormalizesClosure
    simp only [Set.forall_mem_insert,Set.forall_mem_singleton,sl3RelPS,sl3RelPT,sl3RelPV,
      mul_inv_cancel_right]
    exact ⟨sl3E.mul_mem (sl3E.pow_mem s 2) t,sl3E.mul_mem (sl3E.mul_mem z s) t,
      sl3E.mul_mem (sl3E.mul_mem (sl3E.mul_mem z t) q) v⟩
  · rw [sl3RelP2]; exact sl3E.mul_mem (sl3E.pow_mem s 2) q

-- F の位数は 216 である。
theorem sl3F_card : Nat.card sl3F = 216 := by rw [sl3EF.1,sl3E_card]

-- 生成元 U は F に属さない。
theorem sl3U_not_F : sl3U ∉ sl3F := by
  intro h
  have h8 := sl3CD.2.1 _ (sl3DE.2.1 _ (sl3EF.2.1 _ h))
  have h9 : sl3U^9 = 1 := by
    rw [show 9 = 3*3 by decide,pow_mul,sl3RelU3,← pow_mul,mul_comm 2 3,pow_mul,sl3RelZ3,one_pow]
  have u : sl3U ∈ sl3C' := by
    rw [← pow_mul,← pow_mul] at h8
    apply (sl3C'.mul_mem_cancel_left h8).mp
    rw [← pow_succ,h9]; exact one_mem _
  obtain ⟨i,hi,a,ha,e⟩ := sl3AC.2.2 _ u
  have hc : Commute sl3U sl3S := sl3RelUS
  have ca : Commute a sl3S := sl3A_comm ha
  rw [e] at hc
  have ct : Commute (sl3T^i) sl3S := by
    apply mul_left_cancel (a := a)
    rw [← mul_assoc,hc.eq,← mul_assoc,← ca.eq,mul_assoc]
  interval_cases i
  · simp at e
    have m := sl3A_cube ha
    rw [← e,sl3RelU3] at m
    apply sl3Z_ne
    have z := sl3RelZ3
    rw [pow_succ,m,one_mul] at z
    exact z
  · rw [pow_one] at ct; exact sl3NotComm ct.eq
  · have t := ct.pow_left 2
    rw [← pow_mul,show 2*2 = 3+1 by decide,pow_succ,sl3RelT3,one_mul] at t
    exact sl3NotComm t.eq

-- F に U を加えると指数3の拡大 G が得られる。
theorem sl3FG : sl3Step sl3F sl3G sl3U 3 := by
  have : Finite (Subgroup.closure ({sl3S,sl3T,sl3V,sl3P} : Set SL3C)) :=
    sl3FiniteCard sl3F_card (by decide)
  have s : sl3S ∈ sl3F := subset_closure (by simp)
  have t : sl3T ∈ sl3F := subset_closure (by simp)
  have v : sl3V ∈ sl3F := subset_closure (by simp)
  have p : sl3P ∈ sl3F := subset_closure (by simp)
  have q : sl3MinusSwap ∈ sl3F := sl3V_sq ▸ sl3F.pow_mem v 2
  have z := sl3F.pow_mem (sl3HessianChain.2.2.1
    (sl3HessianChain.2.1 (sl3HessianChain.1 sl3Z_mem_C))) 2
  apply sl3Extension _ _ _ sl3U_not_F
  · apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
      have le : sl3F ≤ sl3F ⊔ zpowers sl3U := le_sup_left
      exact ⟨le s,le t,le v,zpowers_le.mp le_sup_right⟩
    · exact sup_le sl3HessianChain.2.2.2 (zpowers_le.mpr (subset_closure (by simp)))
  · apply sl3NormalizesClosure
    simp only [Set.forall_mem_insert,Set.forall_mem_singleton,sl3RelUS,sl3RelUT,sl3RelUP,
      mul_inv_cancel_right]
    exact ⟨s,sl3F.mul_mem (sl3F.pow_mem s 2) t,p,
      sl3F.mul_mem (sl3F.mul_mem (sl3F.mul_mem (sl3F.mul_mem z s) q) v) p⟩
  · rwa [sl3RelU3]

-- ヘッセ群 G の位数は 648 である。
theorem sl3G_card : Nat.card sl3G = 648 := by rw [sl3FG.1,sl3F_card]

end
