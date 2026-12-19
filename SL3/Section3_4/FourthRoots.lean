import SL3.Section3_2.Imprimitive
import SL3.Section3_4.Sixteen
import SL3.Section3_4.SimpleRestrictions

/-! 定理42の第2の場合。4乗根を成分とする行列式1の対角行列は高々16個。
位数8の可換部分群の三つの平行移動には共通の元が生じる。 -/
open Matrix Subgroup Complex
noncomputable section

def sl3SpecialFour (G : Subgroup SL3C) : Prop :=
  ∃ g ∈ G, ∃ P : SL3C, (P*g*P⁻¹).val = diagonal ![I,I,-1]

theorem sl3RotateDiagonal {g P : SL3C} {a b c : ℂ}
    (h : (P*g*P⁻¹).val = diagonal ![a,b,c]) :
    (sl3T*P*g*(sl3T*P)⁻¹).val = diagonal ![b,c,a] := by
  have e : sl3T.val * (P*g*P⁻¹).val = diagonal ![b,c,a] * sl3T.val := by
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl3T,diagonal_mul,mul_diagonal]
  rw [show sl3T*P*g*(sl3T*P)⁻¹ = sl3T*(P*g*P⁻¹)*sl3T⁻¹ by group,
    SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,e,Matrix.mul_assoc,
    ← SpecialLinearGroup.coe_mul,mul_inv_cancel,SpecialLinearGroup.coe_one,Matrix.mul_one]

def sl3FourShift : Fin 3 → Vec3C := ![![1,1,1],![I,I,-1],![-1,-I,-I]]

theorem sl3FourShiftPow (i j : Fin 3) : sl3FourShift i j ^ 4 = 1 := by
  rw [show 4 = 2*2 by decide,pow_mul]
  fin_cases i <;> fin_cases j <;> simp [sl3FourShift]

theorem sl3FourShiftDet (i : Fin 3) :
    sl3FourShift i 0 * sl3FourShift i 1 * sl3FourShift i 2 = 1 := by
  fin_cases i <;> simp [sl3FourShift,← sq]

-- 添字を巡回順に取ると比の対角成分は i, i, -1 の巡回置換になる。
theorem sl3FourShiftRatio {G : Subgroup SL3C} {g P : SL3C} (hg : g ∈ G)
    {i j : Fin 3} (cyc : j = i+1)
    (e : (P*g*P⁻¹).val = diagonal (fun k => sl3FourShift j k / sl3FourShift i k)) :
    sl3SpecialFour G := by
  subst j
  have inv : I⁻¹ = -I := inv_eq_of_mul_eq_one_right (by simp)
  refine ⟨g,hg,?_⟩
  fin_cases i
  · refine ⟨P,?_⟩
    rw [e]; congr 1; funext k; fin_cases k <;> simp [sl3FourShift]
  · have d : (P*g*P⁻¹).val = diagonal ![I,-1,I] := by
      rw [e]; congr 1; funext k; fin_cases k <;> simp [sl3FourShift,div_eq_mul_inv,inv]
    exact ⟨_,sl3RotateDiagonal (sl3RotateDiagonal d)⟩
  · have d : (P*g*P⁻¹).val = diagonal ![-1,I,I] := by
      rw [e]; congr 1; funext k; fin_cases k <;> simp [sl3FourShift,div_eq_mul_inv,inv]
    exact ⟨_,sl3RotateDiagonal d⟩

theorem sl3FourCollision {K : Type} [Finite K] (c : Nat.card K = 8)
    (a : K → Vec3C) (power : ∀ g j, a g j ^ 4 = 1)
    (det : ∀ g, a g 0 * a g 1 * a g 2 = 1)
    (inj : Function.Injective a) :
    ∃ i j : Fin 3, j = i+1 ∧ ∃ g k : K,
      ∀ l, sl3FourShift i l * a g l = sl3FourShift j l * a k l := by
  classical
  let b (x : Fin 3 × K) (l : Fin 3) := sl3FourShift x.1 l * a x.2 l
  have p (x : Fin 3 × K) (l : Fin 3) : b x l ^ 4 = 1 := by
    unfold b; rw [mul_pow,sl3FourShiftPow,power,one_mul]
  have d (x : Fin 3 × K) : b x 0 * b x 1 * b x 2 = 1 := by
    unfold b
    convert congrArg₂ (· * ·) (sl3FourShiftDet x.1) (det x.2) using 1 <;> ring
  have r : IsPrimitiveRoot (sl3Root 4) 4 := Complex.isPrimitiveRoot_exp 4 (by decide)
  choose t ht he using fun x l => r.eq_pow_of_pow_eq_one (p x l)
  let tag (x : Fin 3 × K) : Fin 4 × Fin 4 := (⟨t x 0,ht x 0⟩,⟨t x 1,ht x 1⟩)
  let := Fintype.ofFinite K
  have lt : Fintype.card (Fin 4 × Fin 4) < Fintype.card (Fin 3 × K) := by
    simp [← Nat.card_eq_fintype_card,Nat.card_prod,Nat.card_fin,c]
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt tag lt
  have u : b x 0 = b y 0 := by
    rw [← he,← he,show t x 0 = t y 0 from congrArg (fun z => z.1.val) e]
  have v : b x 1 = b y 1 := by
    rw [← he,← he,show t x 1 = t y 1 from congrArg (fun z => z.2.val) e]
  have w : b x 2 = b y 2 := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (d x))
    rw [d x,u,v,d y]
  have eq (l : Fin 3) : b x l = b y l := by fin_cases l <;> assumption
  have n : x.1 ≠ y.1 := by
    intro h
    apply ne
    refine Prod.ext h (inj ?_)
    funext l
    have s := eq l
    unfold b at s
    rw [h] at s
    apply mul_left_cancel₀ _ s
    intro bad
    have t' := sl3FourShiftPow y.1 l
    rw [bad,zero_pow (by decide : 4 ≠ 0)] at t'
    exact zero_ne_one t'
  have cyc : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ i = j+1 := by decide
  rcases cyc _ _ n with h|h
  · exact ⟨x.1,y.1,h,x.2,y.2,eq⟩
  · exact ⟨y.1,x.1,h,y.2,x.2,fun l => (eq l).symm⟩

theorem sl3FourDiagonal {K : Subgroup SL3C} (card : Nat.card K = 8)
    (c : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x) (exp : ∀ g ∈ K, g^4 = 1) : sl3SpecialFour K := by
  have := sl3FiniteCard card (by decide)
  obtain ⟨P,h⟩ := sl3SimultaneousDiagonal c
  let f := (MulAut.conj P).toMonoidHom.comp K.subtype
  choose a ha using fun g : K => h _ g.property
  have d (g : K) : (f g).val = diagonal (a g) := ha g
  have power (g : K) (i : Fin 3) : a g i ^ 4 = 1 := by
    have eq := congrArg Subtype.val
      (show f g ^ 4 = 1 by rw [← map_pow,show g^4 = 1 from Subtype.ext (exp _ g.property),map_one])
    rw [SpecialLinearGroup.coe_pow,d,diagonal_pow,SpecialLinearGroup.coe_one] at eq
    simpa using congrFun (congrFun eq i) i
  have det (g : K) : a g 0 * a g 1 * a g 2 = 1 := by
    have e := (f g).property
    rw [d,det_diagonal] at e
    simpa [Fin.prod_univ_succ,mul_assoc] using e
  have inj : Function.Injective a := by
    intro x y e
    apply K.subtype_injective
    apply (MulAut.conj P).injective
    exact (show f x = f y from Subtype.ext (by rw [d,d,e]))
  obtain ⟨i,j,cyc,g,k,eq⟩ := sl3FourCollision card a power det inj
  let x := g*k⁻¹
  have mul : (fun l => a x l*a k l) = a g := by
    apply Matrix.diagonal_injective
    rw [← diagonal_mul_diagonal,← d,← d,← d,← SpecialLinearGroup.coe_mul,← map_mul]
    simp [x]
  apply sl3FourShiftRatio (P:=P) x.property cyc
  rw [ha]
  congr 1
  funext l
  have m := eq l
  rw [← mul] at m
  have nz : sl3FourShift i l ≠ 0 := by
    intro u
    have e := sl3FourShiftPow i l
    rw [u,zero_pow (by decide : 4 ≠ 0)] at e
    exact zero_ne_one e
  have nk : a k l ≠ 0 := by
    intro u
    have e := power k l
    rw [u,zero_pow (by decide : 4 ≠ 0)] at e
    exact zero_ne_one e
  apply (eq_div_iff nz).mpr
  apply mul_right_cancel₀ nk
  rw [mul_comm (a x l),mul_assoc]
  exact m

/-- 定理42の 2 群の場合。p.48 で省略された対角行列の可能性も含める。 -/
theorem sl3Theorem42Two {G : Subgroup SL3C} [Finite G] (d : 16 ∣ Nat.card G) :
    sl3HasOrder G 8 ∨ sl3SpecialFour G := by
  obtain ⟨H,ch,le⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two G
    (show 2^4 ∣ Nat.card G from d)
  have := sl3FiniteCard ch (by decide)
  obtain ⟨B,cb,ab⟩ := sl3AbelianEight (Γ:=H) ch
  let K := B.map H.subtype
  have ck : Nat.card K = 8 := (card_map_of_injective H.subtype_injective).trans cb
  have kg : K ≤ G := (map_subtype_le B).trans le
  have comm : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact congrArg H.subtype (congrArg Subtype.val (mul_comm' (⟨x,hx⟩ : B) ⟨y,hy⟩))
  apply or_iff_not_imp_left.mpr
  intro no
  have exp (g : SL3C) (hg : g ∈ K) : g^4 = 1 := by
    have t := K.orderOf_dvd_natCard hg
    rw [ck] at t
    change orderOf g ∣ 2^3 at t
    have v := (Nat.dvd_prime_pow Nat.prime_two).mp t
    obtain ⟨i,hi,e⟩ := v
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [e]
    interval_cases i <;> first | decide | exact (no ⟨g,kg hg,e⟩).elim
  obtain ⟨g,hg,m⟩ := sl3FourDiagonal ck comm exp
  exact ⟨g,kg hg,m⟩

end
