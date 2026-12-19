import SL3.Section34.Simplicity
import SL3.Section36.HessianNormal

/-! §§3.4, 3.6. Sylow 部分群の共役性から 5, 7 次の巡回部分群の安定化群へ帰着。 -/
open Subgroup Matrix
open scoped Pointwise
noncomputable section

theorem sl3SylowAction {K : Subgroup SL3C} [Finite K] {p : ℕ} [Fact p.Prime]
    {x g : SL3C} (hx : x ∈ K) (ord : orderOf x = p)
    (mult : (Nat.card K).factorization p = 1) (hg : g ∈ normalizer (K : Set SL3C)) :
    ∃ k ∈ K, ∃ i < p, (k*g)*x = x^i*(k*g) := by
  let a : K := ⟨x,hx⟩
  let b : K := ⟨g*x*g⁻¹,(mem_normalizer_iff.mp hg x).mp hx⟩
  have card (u : K) (e : orderOf u.val = p) :
      Nat.card (zpowers u) = p ^ (Nat.card K).factorization p := by
    rw [mult,pow_one,Nat.card_zpowers,← orderOf_injective K.subtype K.subtype_injective]
    exact e
  let A := Sylow.ofCard (zpowers a) (card a ord)
  have bo : orderOf b.val = p := by
    change orderOf ((MulAut.conj g).toMonoidHom x) = p
    rw [orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective,ord]
  let B := Sylow.ofCard (zpowers b) (card b bo)
  obtain ⟨k,hk⟩ := MulAction.exists_smul_eq K B A
  have h : k*b*k⁻¹ ∈ zpowers a := by
    change k*b*k⁻¹ ∈ (A : Subgroup K)
    rw [← hk]
    change k*b*k⁻¹ ∈ MulAut.conj k • (zpowers b)
    exact (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨b,mem_zpowers b,rfl⟩
  have h' : (k.val*g)*x*(k.val*g)⁻¹ ∈ zpowers x := by
    obtain ⟨n,e⟩ := h
    refine ⟨n,?_⟩
    have u := congrArg K.subtype e
    rw [map_zpow,map_mul,map_mul,map_inv] at u
    change x^n = k.val*(g*x*g⁻¹)*k.val⁻¹ at u
    change x^n = _
    rw [u,_root_.mul_inv_rev]
    simp [mul_assoc]
  have xp := orderOf_dvd_iff_pow_eq_one.mp ord.dvd
  have ne : x ≠ 1 := by
    intro e
    rw [e,orderOf_one] at ord
    exact (Fact.out : p.Prime).ne_one ord.symm
  obtain ⟨i,hi,e⟩ := sl3PowerRange xp ne h'
  exact ⟨k,k.property,i,hi,by rw [e,inv_mul_cancel_right]⟩

theorem sl3Row {g x : SL3C} {d : Vec3C} (diag : x.val = diagonal d)
    {i : ℕ} (e : g*x = x^i*g) (l : Fin 3) : ∃ j, d j = (d l)^i := by
  have nz : ∃ j, g.val l j ≠ 0 := by
    by_contra! h
    have a := congrArg (fun v : SL3C => v.val l l) (mul_inv_cancel g)
    change (g.val * (g⁻¹).val) l l = (1 : Mat3C) l l at a
    rw [Matrix.mul_apply] at a
    simp [h] at a
  obtain ⟨j,hl⟩ := nz
  have a := congrArg (fun v : SL3C => v.val l j) e
  simp only [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_pow,diag,diagonal_pow,
    mul_diagonal,diagonal_mul,Pi.pow_apply] at a
  exact ⟨j,mul_left_cancel₀ hl (a.trans (mul_comm _ _))⟩

theorem sl3DiagonalCentralizer {g x : SL3C} {d : Vec3C} (diag : x.val = diagonal d)
    (inj : Function.Injective d) (e : g*x = x*g) :
    ∃ a : Vec3C, g.val = diagonal a := by
  refine ⟨fun i => g.val i i,?_⟩
  ext i j
  by_cases h : i = j
  · subst j; simp
  rw [diagonal_apply_ne _ h]
  by_contra ne
  have a := congrArg (fun v : SL3C => v.val i j) e
  simp only [SpecialLinearGroup.coe_mul,diag,mul_diagonal,diagonal_mul] at a
  exact h (inj (mul_left_cancel₀ ne (a.trans (mul_comm _ _))).symm)

theorem sl3ScalarDiag {g : SL3C} {a : Vec3C} (d : g.val = diagonal a)
    (h : ∀ i, a i = a 0) : g ∈ sl3Center := by
  apply mem_center_iff.mpr
  intro k
  apply Subtype.ext
  ext i j
  simp only [SpecialLinearGroup.coe_mul,d,mul_diagonal,diagonal_mul,h i,h j,mul_comm]

def sl3D5 : Vec3C := ![1,sl3Root 5 ^ 4,sl3Root 5]
def sl3D7 : Vec3C := ![sl3Root 7,sl3Root 7 ^ 2,sl3Root 7 ^ 4]

theorem sl3Hdiag : sl3H1.val = diagonal sl3D5 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3D5,sl3H1,diagonal]

theorem sl3Idiag : sl3I1.val = diagonal sl3D7 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3D7,sl3I1,diagonal]

theorem sl3Hinj : Function.Injective sl3D5 := by
  have h : IsPrimitiveRoot (sl3Root 5) 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
  let f : Fin 3 → ℕ := ![0,4,1]
  have d (i : Fin 3) : sl3D5 i = sl3Root 5 ^ f i := by fin_cases i <;> simp [sl3D5,f]
  have b : ∀ i, f i < 5 := by decide
  have fi : Function.Injective f := by unfold Function.Injective; decide
  intro i j e
  rw [d,d] at e
  exact fi (h.pow_inj (b _) (b _) e)

theorem sl3Iinj : Function.Injective sl3D7 := by
  have h : IsPrimitiveRoot (sl3Root 7) 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  let f : Fin 3 → ℕ := ![1,2,4]
  have d (i : Fin 3) : sl3D7 i = sl3Root 7 ^ f i := by fin_cases i <;> simp [sl3D7,f]
  have b : ∀ i, f i < 7 := by decide
  have fi : Function.Injective f := by unfold Function.Injective; decide
  intro i j e
  rw [d,d] at e
  exact fi (h.pow_inj (b _) (b _) e)

theorem sl3HAdjust {g : SL3C} (hg : g ∈ normalizer (sl3H : Set SL3C)) :
    ∃ k ∈ sl3H, k*g*sl3H1 = sl3H1*(k*g) := by
  have := sl3FiniteCard sl3H_card (by decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have a : sl3H1 ∈ sl3H := subset_closure (by simp)
  obtain ⟨k,hk,i,hi,e⟩ := sl3SylowAction a (orderOf_eq_prime sl3H5 sl3H1_ne)
    (by rw [sl3H_card,show 60 = 5 * 12 by decide,
      Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      (by decide : Nat.Prime 5).factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide)]) hg
  obtain ⟨j,h⟩ := sl3Row sl3Hdiag e 2
  have r : IsPrimitiveRoot (sl3Root 5) 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
  have m : i = 1 ∨ i = 4 := by
    fin_cases j
    · have z := r.pow_inj (by decide : 0 < 5) hi (by rw [pow_zero]; exact h)
      subst i
      rw [pow_zero,one_mul] at e
      exact (sl3H1_ne (mul_left_cancel (e.trans (mul_one _).symm))).elim
    · exact .inr (r.pow_inj (by decide : 4 < 5) hi h).symm
    · exact .inl (r.pow_inj (by decide : 1 < 5) hi (by rw [pow_one]; exact h)).symm
  rcases m with rfl|rfl
  · rw [pow_one] at e; exact ⟨k,hk,e⟩
  refine ⟨sl3MinusSwap*k,sl3H.mul_mem (subset_closure (by simp)) hk,?_⟩
  rw [mul_assoc sl3MinusSwap k g,mul_assoc sl3MinusSwap,e,← mul_assoc,← sl3Hreverse,mul_assoc]

theorem sl3IAdjust {g : SL3C} (hg : g ∈ normalizer (sl3I : Set SL3C)) :
    ∃ k ∈ sl3I, k*g*sl3I1 = sl3I1*(k*g) := by
  have := sl3FiniteCard sl3I_card (by decide)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have a : sl3I1 ∈ sl3I := subset_closure (by simp)
  have t : sl3T ∈ sl3I := subset_closure (by simp)
  obtain ⟨k,hk,i,hi,e⟩ := sl3SylowAction a (orderOf_eq_prime sl3I7 sl3I1_ne)
    (by rw [sl3I_card,show 168 = 7 * 24 by decide,
      Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      (by decide : Nat.Prime 7).factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide)]) hg
  obtain ⟨j,h⟩ := sl3Row sl3Idiag e 0
  have r : IsPrimitiveRoot (sl3Root 7) 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  have m : i = 1 ∨ i = 2 ∨ i = 4 := by
    fin_cases j
    · exact .inl (r.pow_inj (by decide : 1 < 7) hi (by rw [pow_one]; exact h)).symm
    · exact .inr (.inl (r.pow_inj (by decide : 2 < 7) hi h).symm)
    · exact .inr (.inr (r.pow_inj (by decide : 4 < 7) hi h).symm)
  rcases m with rfl|rfl|rfl
  · rw [pow_one] at e; exact ⟨k,hk,e⟩
  · refine ⟨sl3T⁻¹*k,sl3I.mul_mem (sl3I.inv_mem t) hk,?_⟩
    have eq : sl3T⁻¹*sl3I1^2 = sl3I1*sl3T⁻¹ := by
      apply mul_right_cancel (b := sl3T)
      rw [mul_assoc,← sl3Iflip,inv_mul_cancel_left,inv_mul_cancel_right]
    rw [mul_assoc sl3T⁻¹ k g,mul_assoc sl3T⁻¹,e,← mul_assoc,eq,mul_assoc]
  refine ⟨sl3T*k,sl3I.mul_mem t hk,?_⟩
  rw [mul_assoc sl3T k g,mul_assoc sl3T,e,← mul_assoc,← sl3Ireverse,mul_assoc]

end
