import SL3.Section3_1.BlockClassification
import SL3.Section3_4.SimpleRestrictions

/-! 定理38 (p.46)。2変数の有限群で位数5または7の二元が可換でなければ、
第2章の分類から二項二十面体群に限られる。 -/
open Matrix MatrixGroups Subgroup
noncomputable section

theorem sl3SixOfBinary (K : Subgroup SL(2, ℂ)) [Finite K] (c : Nat.card K = 120) :
    ∃ w : K, orderOf w = 6 := by
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card K by rw [c]; decide)
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' 3 (show 3 ∣ Nat.card K by rw [c]; decide)
  have sq : x^2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hx.dvd
  have ne : x ≠ 1 := by intro e; rw [e,orderOf_one] at hx; contradiction
  have m := eq_neg_one_of_det_one_of_sq_eq_one x.val.val x.val.property
    (congrArg (fun t : K => t.val.val) (show x*x = 1 by rwa [← pow_two]))
    (fun e => ne (Subtype.ext (Subtype.ext e)))
  have h : Commute x y := by
    refine Subtype.ext (Subtype.ext ?_)
    change x.val.val*y.val.val = y.val.val*x.val.val
    rw [m,neg_mul,mul_neg,one_mul,mul_one]
  exact ⟨x*y,by rw [h.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx,hy]; decide),hx,hy]⟩

theorem sl3OddQuaternion {n : ℕ} [NeZero n] {p : ℕ} (p5 : p = 5 ∨ p = 7)
    (x : QuaternionGroup n) (hx : x^p = 1) :
    ∃ i, x = QuaternionGroup.a i := by
  cases x with
  | a i => exact ⟨i,rfl⟩
  | xa i =>
    have d := orderOf_dvd_iff_pow_eq_one.mpr hx
    rw [QuaternionGroup.orderOf_xa] at d
    rcases p5 with rfl|rfl <;> contradiction

set_option maxHeartbeats 800000 in
theorem sl3PairSL2 (K : Subgroup SL(2, ℂ)) [Finite K] {p : ℕ} (hp : p = 5 ∨ p = 7)
    (x y : K) (hx : x^p = 1) (hy : y^p = 1) (ne : x*y ≠ y*x) :
    p = 5 ∧ Nonempty (K ≃* BI120_subgroup) ∧ ∃ w : K, orderOf w = 6 := by
  have pr : Fact p.Prime := ⟨by rcases hp with rfl|rfl <;> decide⟩
  have nx : x ≠ 1 := by intro h; apply ne; rw [h,one_mul,mul_one]
  have d : p ∣ Nat.card K := by simpa [orderOf_eq_prime hx nx] using orderOf_dvd_natCard x
  rcases theorem_3_iso K with ⟨n,_,⟨e⟩⟩|⟨n,hn,⟨e⟩⟩|⟨e⟩|⟨e⟩|⟨e⟩
  · exfalso
    apply ne
    apply e.injective
    rw [map_mul,map_mul]
    have : IsCyclic (cyclicSubgroup n) := Subgroup.isCyclic_zpowers _
    exact mul_comm' _ _
  · have : NeZero n := ⟨by omega⟩
    obtain ⟨f⟩ := dicyclic_iso n
    let j := e.trans f.symm
    obtain ⟨i,u⟩ := sl3OddQuaternion hp (j x) (by rw [← map_pow,hx,map_one])
    obtain ⟨k,v⟩ := sl3OddQuaternion hp (j y) (by rw [← map_pow,hy,map_one])
    exfalso
    apply ne
    apply j.injective
    rw [map_mul,map_mul,u,v,QuaternionGroup.a_mul_a,QuaternionGroup.a_mul_a,add_comm]
  · obtain ⟨e⟩ := e
    rw [Nat.card_congr e.toEquiv,← BT24_matrices,card_map_of_injective BD4n_faithful,
      BT24_cardinality] at d
    exact ((show ¬ p ∣ 24 by rcases hp with rfl|rfl <;> decide) d).elim
  · obtain ⟨e⟩ := e
    rw [Nat.card_congr e.toEquiv,← BO48_matrices,card_map_of_injective BD4n_faithful,
      BO48_cardinality] at d
    exact ((show ¬ p ∣ 48 by rcases hp with rfl|rfl <;> decide) d).elim
  · obtain ⟨e⟩ := e
    have c : Nat.card K = 120 := by
      rw [Nat.card_congr e.toEquiv,← BI120_matrices,card_map_of_injective BD4n_faithful,BI120_cardinality]
    rw [c] at d
    exact ⟨hp.resolve_right (by intro h; rw [h] at d; exact (by decide : ¬ 7 ∣ 120) d),⟨e⟩,sl3SixOfBinary K c⟩

-- j、E、DE はそれぞれ位数が4、4、3を割るので5乗の像に入る。
theorem sl3BinaryFifths (B : Subgroup BI120_subgroup) (h : ∀ x : BI120_subgroup, x^5 ∈ B) :
    B = ⊤ := by
  let J' : BI120_subgroup := ⟨j,subset_closure (by simp)⟩
  let D' : BI120_subgroup := ⟨D,subset_closure (by simp)⟩
  let E' : BI120_subgroup := ⟨E,subset_closure (by simp)⟩
  have four (x : BI120_subgroup) (e : x^4 = 1) : x ∈ B := by
    have u := h x
    rwa [pow_succ,e,one_mul] at u
  have a := four J' (Subtype.ext BI120_relations.2.1)
  have b := four E' (Subtype.ext (show E^4 = 1 by
    rw [show 4 = 2*2 by decide,pow_mul,BI120_relations.2.2.1,sq,neg_mul_neg,one_mul]))
  have c : D'*E' ∈ B := by
    have e : (D'*E')^3 = 1 := Subtype.ext DE_cube
    have u := h ((D'*E')^2)
    rwa [← pow_mul,show 2*5 = 3*3+1 by decide,pow_succ,pow_mul,e,one_pow,one_mul] at u
  have d := (B.mul_mem_cancel_right b).mp c
  apply Subgroup.map_injective BI120_subgroup.subtype_injective
  rw [Subgroup.map_top,range_subtype]
  apply le_antisymm (map_subtype_le B)
  apply (Subgroup.closure_le _).mpr
  exact Set.insert_subset_iff.mpr ⟨⟨J',a,rfl⟩,Set.insert_subset_iff.mpr
    ⟨⟨D',d,rfl⟩,Set.singleton_subset_iff.mpr ⟨E',b,rfl⟩⟩⟩

theorem sl3BinaryLift {Γ : Type} [Group Γ] [Finite Γ] (f : Γ →* BI120_subgroup)
    (sur : Function.Surjective f) (d : Γ →* ℂˣ) (pow : ∀ x, d x ^ 5 = 1)
    (ne : ∃ x, d x ≠ 1) : 600 ∣ Nat.card Γ := by
  have t : d.ker.map f = ⊤ := by
    apply sl3BinaryFifths
    intro y
    obtain ⟨x,rfl⟩ := sur y
    exact ⟨x^5,MonoidHom.mem_ker.mpr (by rw [map_pow,pow]),map_pow _ _ _⟩
  have k := Subgroup.card_dvd_of_surjective (show Function.Surjective (f.comp d.ker.subtype) by
    intro y
    obtain ⟨x,hx,e⟩ := (show y ∈ d.ker.map f by rw [t]; trivial)
    exact ⟨⟨x,hx⟩,e⟩)
  rw [← BI120_matrices,card_map_of_injective BD4n_faithful,BI120_cardinality] at k
  obtain ⟨x,hx⟩ := ne
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have o : orderOf (d.rangeRestrict x) = 5 := orderOf_eq_prime
    (Subtype.ext (pow x)) (fun e => hx (congrArg Subtype.val e))
  have : Finite d.range := Finite.of_surjective d.rangeRestrict d.rangeRestrict_surjective
  have m := orderOf_dvd_natCard (d.rangeRestrict x)
  rw [o] at m
  rw [card_eq_card_quotient_mul_card_subgroup d.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange d).toEquiv]
  exact Nat.mul_dvd_mul m k

end
