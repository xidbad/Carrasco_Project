import SL3.Section3_4.ThreePrimeBound

/-! 系40に向けて、位数9の元と可換な素数位数の元の寄与を評価する。 -/
open Subgroup
open scoped Classical
noncomputable section
variable {G : Subgroup SL3C} [Finite G] {p : ℕ} [Fact p.Prime]

-- 非スカラーの元を含む可換部分群では、一次指標の重複度は高々2なので重みの平均は5以下。
theorem sl3TraceFive (A : Subgroup G) [IsMulCommutative A] [Fintype A]
    (x : A) (ns : x.val.val ∉ sl3Center) :
    ∑ y : A, sl3TraceWeight y.val ≤ 5 * (Nat.card A : ℝ) := by
  obtain ⟨χ,h,t⟩ := sl3TraceSplitScalar A
  have ne : ¬ (χ 0 = χ 1 ∧ χ 0 = χ 2) := by
    rintro ⟨a,b⟩
    apply ns
    apply h
    intro i
    fin_cases i <;> simp [← a,← b]
  let F := fun (i j : Fin 3) (y : A) => (χ i y * χ j y⁻¹).re
  have e (y : A) : sl3TraceWeight y.val = ∑ i, ∑ j, F i j y := by
    change (y.val.val.val.trace * (y⁻¹).val.val.val.trace).re = _
    simp only [t,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,F]
    rw [Finset.sum_comm]
  have pair (i j : Fin 3) : ∑ y : A, F i j y =
      if χ i = χ j then (Nat.card A : ℝ) else 0 := by
    split
    · exact (sl3TracePair _ _).2 ‹_›
    exact sl3TracePairZero _ _ ‹_›
  simp_rw [e]
  rw [Finset.sum_comm]
  have r (i : Fin 3) : ∑ y : A, ∑ j, F i j y = ∑ j, ∑ y : A, F i j y := Finset.sum_comm
  simp_rw [r,pair]
  simp only [Fin.sum_univ_three,ite_true]
  have z : (0 : ℝ) ≤ Nat.card A := by positivity
  by_cases a : χ 0 = χ 1
  · have b : χ 0 ≠ χ 2 := fun v => ne ⟨a,v⟩
    simp [← a,b,Ne.symm b]; linarith
  by_cases b : χ 0 = χ 2
  · simp [← b,a,Ne.symm a]; linarith
  by_cases c : χ 1 = χ 2
  · simp [← c,a,Ne.symm a]; linarith
  simp [a,b,c,Ne.symm a,Ne.symm b,Ne.symm c]; linarith

-- p と互いに素な位数の非スカラー元があるとき、p の倍数の位数をもつ元の寄与を強める。
theorem sl3TracePartFive (C : Subgroup G) [IsMulCommutative C] [Fintype C]
    (d : p ∣ Nat.card C) (x : C) (ns : x.val.val ∉ sl3Center) (np : ¬ p ∣ orderOf x) :
    (3*(p : ℝ)-5)*Nat.card C ≤
      p * ∑ y : {y : C // p ∣ orderOf y}, sl3TraceWeight y.val.val := by
  let B := sl3PrimeComplement C p
  let A := B.map C.subtype
  have : IsMulCommutative A := by
    apply IsMulCommutative.of_comm
    rintro ⟨_,⟨a,_,rfl⟩⟩ ⟨_,⟨b,_,rfl⟩⟩
    exact Subtype.ext (congrArg C.subtype (mul_comm' a b))
  let := Fintype.ofFinite A
  let e := B.equivMapOfInjective C.subtype C.subtype_injective
  have t := sl3TraceFive A (e ⟨x,np⟩) ns
  rw [← Equiv.sum_comp e.toEquiv,card_map_of_injective C.subtype_injective] at t
  let f : {y : C // ¬ p ∣ orderOf y} ≃ B := Equiv.refl _
  rw [← Equiv.sum_comp f] at t
  change ∑ y : {y : C // ¬ p ∣ orderOf y}, sl3TraceWeight y.val.val ≤ 5*(Nat.card B : ℝ) at t
  have u := sl3AbelianTrace C
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y : C => p ∣ orderOf y)] at u
  have b : (p : ℝ)*(Nat.card B : ℝ) ≤ Nat.card C := by
    have l := sl3AbelianDensity d
    have v := congrArg (p * ·) (Set.ncard_add_ncard_compl (sl3DivisibleElements C p))
    rw [mul_add] at v
    rw [Nat.sub_mul,one_mul] at l
    have w : Nat.card B = (sl3DivisibleElements C p)ᶜ.ncard := Nat.card_coe_set_eq _
    rw [w]
    exact_mod_cast (show p*(sl3DivisibleElements C p)ᶜ.ncard ≤ Nat.card C by omega)
  have pos : (0 : ℝ) ≤ p := by positivity
  linarith only [mul_le_mul_of_nonneg_left u pos,mul_le_mul_of_nonneg_left t pos,b]

-- 位数9pの元があれば、どのシロー p 部分群の中心化群にも位数9の元がある。
theorem sl3NineInCentralizer (hp : sl3Primitive G) (big : 5 ≤ p)
    (o : sl3HasOrder G (9*p)) (P : Sylow p G) :
    ∃ y : G, y ∈ centralizer (P : Set G) ∧ orderOf y = 9 := by
  obtain ⟨a,ha,e⟩ := o
  let g : G := ⟨a,ha⟩
  have og : orderOf g = 9*p := (orderOf_injective G.subtype G.subtype_injective g).symm.trans e
  let x := g^(orderOf g / p)
  let y := g^(orderOf g / 9)
  have ox : orderOf x = p := orderOf_pow_orderOf_div (orderOf_pos g).ne' (by rw [og]; exact dvd_mul_left _ _)
  have oy : orderOf y = 9 := orderOf_pow_orderOf_div (orderOf_pos g).ne' (by rw [og]; exact dvd_mul_right _ _)
  obtain ⟨Q,l⟩ := (IsPGroup.of_card (show Nat.card (zpowers x) = p^1 by
    rw [pow_one]; exact (Nat.card_zpowers _).trans ox)).exists_le_sylow
  obtain ⟨k,rfl⟩ := MulAction.exists_smul_eq G Q P
  let f := (MulAut.conj k).toMonoidHom
  have inj : Function.Injective f := (MulAut.conj k).injective
  have mx : f x ∈ k • Q := by
    change f x ∈ (k • Q).toSubgroup
    rw [Sylow.coe_subgroup_smul]
    exact ⟨x,l (mem_zpowers _),rfl⟩
  refine ⟨f y,?_,(orderOf_injective f inj y).trans oy⟩
  have reg : sl3RegularPrime G p := sl3RegularOfDistinct (Fact.out : p.Prime).pos
    (sl3PrimeDistinct hp Fact.out big)
  exact sl3CentralOfRegular reg _ mx ((orderOf_injective f inj x).trans ox)
    ((((Commute.refl g).pow_left _).pow_right _).map f)

-- 位数9pの元があれば、指標の直交関係から得る下界で9を5に置き換えられる。
theorem sl3NineDensity [Fintype G] (hp : sl3Primitive G) (big : 5 ≤ p)
    (o : sl3HasOrder G (9*p)) (d : p ∣ Nat.card G) (b : ℕ)
    (bound : ∀ P : Sylow p G, (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) ≤ b) :
    (3*(p : ℝ)-5)*Nat.card G ≤ b*p*sl3PrimeWeight G p := by
  have pr := (Fact.out : p.Prime)
  have reg : sl3RegularPrime G p := sl3RegularOfDistinct pr.pos (sl3PrimeDistinct hp pr big)
  have l : (5 : ℝ) ≤ p := by exact_mod_cast big
  have t := sl3WeightedDensityOfPart reg d 5 b (by push_cast; linarith) (by
    intro P C eq ab fin dx
    obtain ⟨y,my,oy⟩ := sl3NineInCentralizer hp big o P
    let x : C := ⟨y,eq.ge my⟩
    have ns : y.val ∉ sl3Center := by
      intro m
      have := sl3FiniteCard sl3Center_card (by decide)
      have h := sl3Center.orderOf_dvd_natCard m
      rw [sl3Center_card,show orderOf y.val = 9 from
        (orderOf_injective G.subtype G.subtype_injective y).trans oy] at h
      contradiction
    have np : ¬ p ∣ orderOf x := by
      rw [← orderOf_injective C.subtype C.subtype_injective x,show C.subtype x = y from rfl,oy]
      intro a
      have h := pr.dvd_of_dvd_pow (show p ∣ 3^2 from a)
      have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
    simpa using sl3TracePartFive C dx x ns np) bound
  simpa using t

-- 単位元の重みは正なので、p の倍数の位数をもつ元だけでは全体の重みに達しない。
theorem sl3PrimeStrict [Fintype G] (hp : sl3Primitive G) :
    sl3PrimeWeight G p < (Nat.card G : ℝ) := by
  have t := sl3TraceTotal hp.1
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y : G => p ∣ orderOf y)] at t
  rw [← t]
  apply lt_add_of_pos_right
  apply Finset.sum_pos' (fun y _ => (sl3TraceRange y.val).1)
  refine ⟨⟨1,by rw [orderOf_one]; exact (Fact.out : p.Prime).not_dvd_one⟩,Finset.mem_univ _,?_⟩
  change 0 < sl3TraceWeight (1 : G)
  norm_num [sl3TraceWeight,Matrix.trace,Fin.sum_univ_three]

-- 位数9pの元があれば、正規化群の共役作用の位数は少なくとも一つのシロー部分群で3となる。
theorem sl3NineAction (hp : sl3Primitive G) (big : 5 ≤ p)
    (o : sl3HasOrder G (9*p)) (d : p ∣ Nat.card G) :
    ∃ P : Sylow p G, (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) = 3 := by
  let := Fintype.ofFinite G
  by_contra! h
  have t := sl3NineDensity hp big o d 2 (fun P => by
    have := sl3PrimeCyclic hp big P.toSubgroup P.isPGroup
    have a := sl3PrimeActionBound P d
    have n := h P
    omega)
  have l : (5 : ℝ) ≤ p := by exact_mod_cast big
  have pos : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  push_cast at t
  linarith only [t,mul_le_mul_of_nonneg_right l pos.le,
    mul_lt_mul_of_pos_left (sl3PrimeStrict (p:=p) hp) (show (0 : ℝ) < p by linarith)]

-- 系40の位数45の場合。シロー5部分群への共役作用の位数は2以下である。
theorem sl3No45 (hp : sl3Primitive G) : ¬ sl3HasOrder G 45 := by
  intro o
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have d : 5 ∣ Nat.card G := by
    obtain ⟨x,hx,e⟩ := o
    exact (by decide : 5 ∣ 45).trans (e ▸ G.orderOf_dvd_natCard hx)
  obtain ⟨P,h⟩ := sl3NineAction hp (by decide : 5 ≤ 5) o d
  have := sl3FiveActionBound hp d P
  omega
end
