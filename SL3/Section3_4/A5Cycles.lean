import SL3.Section3_4.Order60

/-! §3.4.1　A₅ の巡回部分群と5サイクルを二乗に移す自己同型。 -/
open Equiv Equiv.Perm Subgroup
noncomputable section

abbrev SL3Alt5 := alternatingGroup (Fin 5)

theorem sl3Alt5Orders (x : SL3Alt5) :
    x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 5 := by
  by_cases hx : x = 1
  · exact .inl hx
  right
  rw [← orderOf_injective SL3Alt5.subtype SL3Alt5.subtype_injective x]
  let g := x.val
  have sign : Perm.sign g = 1 := Perm.mem_alternatingGroup.mp x.property
  rw [sign_of_cycleType] at sign
  have bound : g.cycleType.sum ≤ 5 := sum_cycleType_le g
  have min : ∀ a ∈ g.cycleType, 2 ≤ a := fun _ m => two_le_of_mem_cycleType m
  change orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5
  rw [← lcm_cycleType]
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero (show g.cycleType ≠ 0 from
    fun e => hx (Subtype.ext (cycleType_eq_zero.mp e)))
  obtain ⟨s,e⟩ := Multiset.exists_cons_of_mem ha
  rw [e] at min sign bound ⊢
  have la := min _ (Multiset.mem_cons_self _ _)
  rcases s.empty_or_exists_mem with rfl|⟨b,hb⟩
  · simp at bound
    interval_cases a <;> first | decide | revert sign; decide
  have lb := min b (Multiset.mem_cons_of_mem hb)
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hb
  simp only [Multiset.sum_cons] at bound
  rcases t.empty_or_exists_mem with rfl|⟨c,hc⟩
  · simp only [Multiset.sum_zero] at bound
    have : a = 2 ∧ b = 2 ∨ a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2 := by omega
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | decide | revert sign; decide
  · have lc := min c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc))
    obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem hc
    rw [Multiset.sum_cons] at bound; omega

-- 位数3,5の部分群はそれぞれ Sylow 部分群である。
theorem sl3Alt5Power {p : ℕ} [Fact p.Prime] (hp : p = 3 ∨ p = 5)
    {x y : SL3Alt5} (hx : orderOf x = p) (hy : orderOf y = p) :
    ∃ a : SL3Alt5, ∃ n < p, y = a*x^n*a⁻¹ := by
  classical
  have c : Nat.card SL3Alt5 = 60 := by rw [nat_card_alternatingGroup,Nat.card_fin]; decide
  have h (z : SL3Alt5) (o : orderOf z = p) : ∃ P : Sylow p SL3Alt5, P.toSubgroup = zpowers z := by
    have card := (Nat.card_zpowers z).trans o
    have v : ¬ p ∣ (zpowers z).index := by
      intro m
      have d : p*p ∣ 60 := by
        rw [← c,← (zpowers z).card_mul_index,card]
        exact Nat.mul_dvd_mul_left p m
      rcases hp with rfl|rfl <;> contradiction
    exact ⟨(IsPGroup.of_card (show Nat.card (zpowers z) = p^1 from card.trans (pow_one p).symm)).toSylow v,rfl⟩
  obtain ⟨P,hP⟩ := h x hx
  obtain ⟨Q,hQ⟩ := h y hy
  obtain ⟨a,ha⟩ := MulAction.exists_smul_eq SL3Alt5 P Q
  have m : y ∈ (a • P : Sylow p SL3Alt5) := by rw [ha]; change y ∈ Q.toSubgroup; rw [hQ]; exact mem_zpowers _
  change y ∈ ((a • P : Sylow p SL3Alt5) : Set SL3Alt5) at m
  rw [Sylow.coe_smul] at m
  obtain ⟨z,hz,e⟩ := m
  change z ∈ P.toSubgroup at hz
  rw [hP,(isOfFinOrder_of_finite x).mem_zpowers_iff_mem_range_orderOf,hx,Finset.mem_image] at hz
  obtain ⟨i,hi,rfl⟩ := hz
  exact ⟨a,i,Finset.mem_range.mp hi,e.symm⟩

def sl3AltFive : SL3Alt5 := ⟨sl3Hx,by simp [sl3Hx]⟩
def sl3AltThree : SL3Alt5 := ⟨swap 0 1 * swap 1 2,by simp⟩
def sl3AltFlip : SL3Alt5 := ⟨sl3Hy,by simp [sl3Hy]⟩
def sl3AltTwist : MulAut SL3Alt5 :=
  MulAut.conjNormal (swap 1 2 * swap 2 4 * swap 4 3 : Perm (Fin 5))

theorem sl3AltTwistFive : sl3AltTwist sl3AltFive = sl3AltFive^2 := by
  apply Subtype.ext
  rw [sl3AltTwist,MulAut.conjNormal_apply,Subgroup.coe_pow]
  apply Equiv.ext; intro i; fin_cases i <;> decide
theorem sl3AltFiveOrder : orderOf sl3AltFive = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by apply Subtype.ext; change sl3Hx^5 = 1; decide)
    (fun e => (by decide : sl3Hx ≠ 1) (congrArg Subtype.val e))
theorem sl3AltThreeOrder : orderOf sl3AltThree = 3 := by
  exact orderOf_eq_prime (by apply Subtype.ext; change (swap 0 1 * swap 1 2 : Perm (Fin 5))^3 = 1; decide)
    (fun e => (by decide : (swap 0 1 * swap 1 2 : Perm (Fin 5)) ≠ 1) (congrArg Subtype.val e))

theorem sl3AltFiveInv : sl3AltFlip*sl3AltFive*sl3AltFlip⁻¹ = sl3AltFive⁻¹ := by
  apply Subtype.ext
  change sl3Hy*sl3Hx*sl3Hy⁻¹ = sl3Hx⁻¹
  decide
theorem sl3AltThreeInv : ∃ a : SL3Alt5, a*sl3AltThree*a⁻¹ = sl3AltThree⁻¹ := by
  refine ⟨⟨swap 0 1 * swap 3 4,by simp⟩,?_⟩
  apply Subtype.ext
  change (swap 0 1 * swap 3 4 : Perm (Fin 5)) * (swap 0 1 * swap 1 2) *
    (swap 0 1 * swap 3 4)⁻¹ = (swap 0 1 * swap 1 2)⁻¹
  decide

end
