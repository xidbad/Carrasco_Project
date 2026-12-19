import SL3.Section3_5.ValentinerSylow

/-! §3.5.3　(E) を含む位数1080の群で、(E) の外の元を Sylow 2 部分群から選ぶ。 -/
open Subgroup
noncomputable section

theorem sl3VOrder : orderOf sl3V = 4 := by
  have d : orderOf sl3V ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [show 4 = 2*2 by decide,pow_mul,sl3V_sq,sl3RelQ2])
  have n : ¬ orderOf sl3V ∣ 2 := by
    intro m
    have u := orderOf_dvd_iff_pow_eq_one.mp m
    rw [sl3V_sq] at u
    exact sl3Q_not_C (u.symm ▸ sl3C'.one_mem)
  have h := Nat.le_of_dvd (by decide : 0 < 4) d
  interval_cases e : orderOf sl3V <;> simp_all

theorem sl3ValentinerTwo {H : Subgroup SL3C} (a : sl3E ≤ H)
    (c : Nat.card H = 1080) :
    ∃ x ∈ H, x ∉ sl3E ∧ x^2 ∈ zpowers sl3V ∧ x ∈ normalizer (zpowers sl3V : Set SL3C) := by
  have := sl3FiniteCard c (by decide)
  let v : H := ⟨sl3V,a sl3V_mem⟩
  have cv : Nat.card (zpowers v) = 2^2 :=
    (Nat.card_zpowers v).trans ((orderOf_injective H.subtype H.subtype_injective v).symm.trans sl3VOrder)
  obtain ⟨P,hp⟩ := (IsPGroup.of_card cv).exists_le_sylow
  let S := P.toSubgroup.map H.subtype
  have cs : Nat.card S = 8 := (card_map_of_injective H.subtype_injective).trans
    (sl3ColeCard (k:=3) P (by rw [c]; decide) (by rw [c]; decide))
  have le : zpowers sl3V ≤ S := zpowers_le.mpr ⟨v,hp (mem_zpowers v),rfl⟩
  have i := ((zpowers sl3V).subgroupOf S).index_mul_card
  rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv,Nat.card_zpowers,sl3VOrder,cs] at i
  have two : ((zpowers sl3V).subgroupOf S).index = 2 := by omega
  have n : S ≤ normalizer (zpowers sl3V : Set SL3C) :=
    (normal_subgroupOf_iff_le_normalizer le).mp (normal_of_index_eq_two two)
  have out : ¬ S ≤ sl3E := by
    intro h
    have d := card_dvd_of_le h
    rw [cs,sl3E_card] at d
    contradiction
  obtain ⟨x,hx,ne⟩ := Set.not_subset.mp out
  exact ⟨x,map_subtype_le P.toSubgroup hx,ne,sq_mem_of_index_two two (⟨x,hx⟩ : S),n hx⟩

-- 位数4の巡回群の自己同型は恒等または反転なので、どちらも V² を固定する。
theorem sl3ValentinerSwap {x : SL3C} (n : x ∈ normalizer (zpowers sl3V : Set SL3C)) :
    Commute x sl3MinusSwap := by
  have m := (mem_normalizer_iff.mp n _).mp (mem_zpowers sl3V)
  have f : IsOfFinOrder sl3V := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨4,by decide,orderOf_dvd_iff_pow_eq_one.mp sl3VOrder.dvd⟩
  rw [f.mem_zpowers_iff_mem_range_orderOf,sl3VOrder,Finset.mem_image] at m
  obtain ⟨i,hi,e⟩ := m
  rw [Finset.mem_range] at hi
  have u : x*sl3MinusSwap*x⁻¹ = (sl3V^i) ^ (2 : ℕ) := by
    rw [← sl3V_sq]
    change MulAut.conj x (sl3V^2) = _
    rw [map_pow]
    exact congrArg (fun g : SL3C => g^2) e.symm
  have ne : x*sl3MinusSwap*x⁻¹ ≠ 1 := by
    intro h
    have v : sl3MinusSwap = 1 := (MulAut.conj x).injective (h.trans (map_one _).symm)
    exact sl3Q_not_C (v.symm ▸ sl3C'.one_mem)
  rw [← pow_mul,mul_comm,pow_mul,sl3V_sq] at u
  have eq : x*sl3MinusSwap*x⁻¹ = sl3MinusSwap := by
    interval_cases i
    · rw [pow_zero] at u; contradiction
    · rwa [pow_one] at u
    · rw [sl3RelQ2] at u; contradiction
    · rwa [pow_succ,sl3RelQ2,one_mul] at u
  exact (mul_inv_eq_iff_eq_mul.mp eq)
