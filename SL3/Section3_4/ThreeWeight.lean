import SL3.Section3_4.ThreeCore

/-! トレース零の元を含む可換部分群における指標の重み。 -/
open Subgroup
open scoped Classical
noncomputable section
variable {G : Subgroup SL3C} [Finite G]

-- 零和になる三つの単位複素数は相異なる。
theorem sl3UnitSumDistinct (a : Fin 3 → ℂ) (n : ∀ i, ‖a i‖ = 1)
    (e : ∑ i, a i = 0) : Function.Injective a := by
  rw [Fin.sum_univ_three] at e
  have bad (i j : Fin 3) (h : a j = -(2*a i)) : False := by
    have t := n j
    rw [h,norm_neg,norm_mul,n] at t
    norm_num at t
  have h : a 0 ≠ a 1 := fun v => bad 0 2 (by linear_combination e + v)
  have k : a 0 ≠ a 2 := fun v => bad 0 1 (by linear_combination e + v)
  have l : a 1 ≠ a 2 := fun v => bad 1 0 (by linear_combination e + v)
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all only [Fin.zero_eta,ne_eq] <;> grind

-- トレース零の元があれば三つの一次指標が相異なるので、重みの平均はちょうど3である。
theorem sl3TraceExact (A : Subgroup G) [IsMulCommutative A] [Fintype A]
    (x : A) (z : x.val.val.val.trace = 0) :
    ∑ y : A, sl3TraceWeight y.val = 3 * (Nat.card A : ℝ) := by
  obtain ⟨χ,t⟩ := sl3TraceSplit A
  rw [t] at z
  have n (i : Fin 3) : ‖χ i x‖ = 1 := IsOfFinOrder.norm_eq_one (by
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf x,orderOf_pos x,by rw [← map_pow,pow_orderOf_eq_one,map_one]⟩)
  have inj : Function.Injective χ := fun i j e =>
    sl3UnitSumDistinct (fun l => χ l x) n z (congrArg (fun f : A →* ℂ => f x) e)
  let F := fun (i j : Fin 3) (y : A) => (χ i y * χ j y⁻¹).re
  have e (y : A) : sl3TraceWeight y.val = ∑ i, ∑ j, F i j y := by
    change (y.val.val.val.trace * (y⁻¹).val.val.val.trace).re = _
    simp only [t,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,F]
    rw [Finset.sum_comm]
  simp_rw [e]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : Fin 3, (Nat.card A : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm,Finset.sum_eq_single i]
      · exact (sl3TracePair (χ i) (χ i)).2 rfl
      · exact fun j _ ne => sl3TracePairZero _ _ (fun h => ne (inj h.symm))
      simp
    _ = _ := by simp

-- 指数3以上の部分群を除いても、元の群の位数の2倍以上の重みが残る。
theorem sl3TraceOutside (C : Subgroup G) [IsMulCommutative C] [Fintype C]
    (B : Subgroup C) (i : 3 ≤ B.index) (x : C) (m : x ∈ B)
    (z : x.val.val.val.trace = 0) :
    2 * (Nat.card C : ℝ) ≤ ∑ y : {y : C // y ∉ B}, sl3TraceWeight y.val.val := by
  let A := B.map C.subtype
  have : IsMulCommutative A := by
    apply IsMulCommutative.of_comm
    rintro ⟨_,⟨a,_,rfl⟩⟩ ⟨_,⟨b,_,rfl⟩⟩
    exact Subtype.ext (congrArg C.subtype (mul_comm' a b))
  let := Fintype.ofFinite A
  let e := B.equivMapOfInjective C.subtype C.subtype_injective
  have t := sl3TraceExact A (e ⟨x,m⟩) z
  rw [← Equiv.sum_comp e.toEquiv,card_map_of_injective C.subtype_injective] at t
  have u := sl3AbelianTrace C
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y : C => y ∈ B)] at u
  have b : 3*(Nat.card B : ℝ) ≤ Nat.card C := by
    exact_mod_cast (Nat.mul_le_mul_right (Nat.card B) i).trans B.index_mul_card.le
  change ∑ y : {y : C // y ∈ B}, sl3TraceWeight y.val.val = 3*(Nat.card B : ℝ) at t
  linarith only [u,b,t]

-- 3と互いに素な m に対し、3m 乗がスカラーとなる元は高々全体の三分の一である。
theorem sl3PowerIndex (C : Subgroup G) [IsMulCommutative C] (d : 81 ∣ Nat.card C)
    {m : ℕ} (co : Nat.Coprime 3 m) (B : Subgroup C)
    (h : ∀ y ∈ B, y.val^(3*m) ∈ sl3Scalars G) : 3 ≤ B.index := by
  by_contra! l
  have pos := Nat.pos_of_ne_zero (show B.index ≠ 0 by
    intro a
    have t := B.index_mul_card
    rw [a,zero_mul] at t
    exact Nat.card_pos.ne' t.symm)
  have cp : Nat.Coprime 81 B.index := by interval_cases B.index <;> decide
  rw [← B.index_mul_card] at d
  obtain ⟨D,c,le⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_three B
    (show 3^4 ∣ Nat.card B from cp.dvd_of_dvd_mul_left d)
  let A := D.map C.subtype
  have ca : Nat.card A = 81 := (card_map_of_injective C.subtype_injective).trans c
  have : IsMulCommutative A := by
    apply IsMulCommutative.of_comm
    rintro ⟨_,⟨a,_,rfl⟩⟩ ⟨_,⟨b,_,rfl⟩⟩
    exact Subtype.ext (congrArg C.subtype (mul_comm' a b))
  let q := QuotientGroup.mk' (sl3Scalars G)
  have sub : (sl3CubeHom A).range ≤ sl3Scalars G := by
    rintro _ ⟨⟨_,⟨y,hy,rfl⟩⟩,rfl⟩
    change y.val^3 ∈ sl3Scalars G
    apply (QuotientGroup.eq_one_iff _).mp
    change q (y.val^3) = 1
    have a : q (y.val^3)^m = 1 := by
      rw [← map_pow,← pow_mul]
      exact (QuotientGroup.eq_one_iff _).mpr (h y (le hy))
    have b : q (y.val^3)^81 = 1 := by
      have t := D.orderOf_dvd_natCard hy
      rw [c] at t
      change orderOf y ∣ 81 at t
      rw [← map_pow,← pow_mul,mul_comm,pow_mul]
      have u : C.subtype y ^ 81 = 1 := by rw [← map_pow,orderOf_dvd_iff_pow_eq_one.mp t,map_one]
      change y.val^81 = 1 at u
      rw [u,one_pow,map_one]
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (co.pow_left 4)
      (orderOf_dvd_iff_pow_eq_one.mpr b) (orderOf_dvd_iff_pow_eq_one.mpr a))
  have := sl3FiniteCard sl3Center_card (by decide)
  have b : Nat.card (sl3CubeHom A).range ≤ 3 := by
    apply le_trans (Nat.le_of_dvd Nat.card_pos (card_dvd_of_le sub))
    apply le_trans _ sl3Center_card.le
    exact Nat.card_le_card_of_injective (fun x : sl3Scalars G => (⟨x.val.val,x.property⟩ : sl3Center))
      (fun x y e => by apply Subtype.ext; apply Subtype.ext; exact congrArg (fun a : sl3Center => a.val) e)
  have t := sl3CubeSize A
  omega
end
