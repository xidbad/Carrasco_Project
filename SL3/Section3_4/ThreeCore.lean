import SL3.Section3_4.LargePrimeBound

/-! 非可換な有限3群の中で、指数が高々3の可換部分群を取り出す。 -/
open Matrix Subgroup
noncomputable section

-- 共役で非自明なスカラー倍に移る行列のトレースは零になる。
theorem sl3TwistedTrace {x c g : SL3C} (sc : c ∈ sl3Center) (ne : c ≠ 1)
    (e : g*x*g⁻¹ = c*x) : x.val.trace = 0 := by
  obtain ⟨r,_,h⟩ := SpecialLinearGroup.mem_center_iff.mp sc
  have n : r ≠ 1 := by
    intro a
    apply ne
    apply Subtype.ext
    rw [← h,a,map_one]; rfl
  have t := congrArg (fun y : SL3C => y.val.trace) e
  simp only [SpecialLinearGroup.coe_mul,trace_mul_cycle g.val x.val,
    ← SpecialLinearGroup.coe_mul g⁻¹ g,inv_mul_cancel,SpecialLinearGroup.coe_one,one_mul,
    ← h,scalar_apply,← smul_eq_diagonal_mul,trace_smul,smul_eq_mul] at t
  exact (mul_eq_zero.mp (show (r-1)*x.val.trace = 0 by rw [sub_mul,one_mul,← t,sub_self])).resolve_left
    (sub_ne_zero.mpr n)

-- トレースと二乗のトレースが零なら、行列式1より各固有値の三乗は1になる。
theorem sl3TraceCube {x : SL3C} (fin : IsOfFinOrder x)
    (a : x.val.trace = 0) (b : (x^2).val.trace = 0) : x^3 = 1 := by
  have : Finite (zpowers x) := fin.finite_zpowers
  have c : ∀ u ∈ zpowers x, ∀ v ∈ zpowers x, u*v = v*u := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ((Commute.refl x).zpow_left i |>.zpow_right j).eq
  obtain ⟨P,m⟩ := sl3SimultaneousDiagonal c
  obtain ⟨d,e⟩ := m x (mem_zpowers x)
  let f := MulAut.conj P
  change (f x).val = diagonal d at e
  have tr (y : SL3C) : (f y).val.trace = y.val.trace := by
    change (P*y*P⁻¹).val.trace = _
    rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,trace_mul_cycle,
      ← SpecialLinearGroup.coe_mul,inv_mul_cancel,SpecialLinearGroup.coe_one,one_mul]
  rw [← tr x,e,trace_diagonal,Fin.sum_univ_three] at a
  rw [← tr (x^2),map_pow,SpecialLinearGroup.coe_pow,e,diagonal_pow,trace_diagonal,
    Fin.sum_univ_three] at b
  have u : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 0 := b
  have det := (f x).property
  rw [e,det_diagonal,Fin.prod_univ_three] at det
  have t : d 0*d 1 + d 1*d 2 + d 2*d 0 = 0 := by
    linear_combination ((d 0+d 1+d 2)*a-u)/2
  have q (i : Fin 3) : d i ^ 3 = 1 := by
    fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;>
      first | linear_combination d 0^2*a - d 0*t + det
            | linear_combination d 1^2*a - d 1*t + det
            | linear_combination d 2^2*a - d 2*t + det
  apply f.injective
  apply Subtype.ext
  rw [map_pow,map_one,SpecialLinearGroup.coe_pow,e,diagonal_pow,SpecialLinearGroup.coe_one,
    ← diagonal_one]
  exact congrArg diagonal (funext q)

variable {G : Subgroup SL3C} [Finite G]

-- 3群をその中心で割った商の中心から位数3の元を持ち上げる。
-- 元の群が非可換なら、この持ち上げの共役はスカラー倍に限られる。
set_option maxHeartbeats 400000 in
theorem sl3ThreeCore (pg : IsPGroup 3 G) (na : ¬ IsMulCommutative G) :
    ∃ x : G, x.val ∉ sl3Center ∧ x^3 = 1 ∧ x.val.val.trace = 0 ∧
      (centralizer ({x} : Set G)).index ≤ 3 := by
  let Z := center G
  let q := QuotientGroup.mk' Z
  have : Nontrivial (G ⧸ Z) := QuotientGroup.nontrivial_iff.mpr (mt center_eq_top_iff.mp na)
  have := (pg.to_quotient Z).center_nontrivial
  obtain ⟨v,o⟩ := sl3OrderPrimeIn ((pg.to_quotient Z).to_subgroup (center (G ⧸ Z)))
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective Z v.val
  change q x = v.val at hx
  have oe : orderOf (q x) = 3 := hx.symm ▸ (orderOf_injective _ (center (G ⧸ Z)).subtype_injective v).trans o
  have nz : x ∉ Z := by
    intro h
    have u : q x = 1 := (QuotientGroup.eq_one_iff x).mpr h
    rw [u,orderOf_one] at oe
    contradiction
  have cube : x^3 ∈ Z := (QuotientGroup.eq_one_iff _).mp (show q (x^3) = 1 by
    rw [map_pow]; exact orderOf_dvd_iff_pow_eq_one.mp oe.dvd)
  have sc (g : G) : (g*x*g⁻¹*x⁻¹).val ∈ sl3Center := by
    let c := g*x*g⁻¹*x⁻¹
    have central : c ∈ Z := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (g*x*g⁻¹*x⁻¹) = 1
      have m := mem_center_iff.mp v.property (q g)
      rw [map_mul,map_mul,map_mul,map_inv,map_inv,hx,m,mul_inv_cancel_right,mul_inv_cancel]
    have cp : c^3 = 1 := by
      apply mul_right_cancel (b:=x^3)
      rw [one_mul,← (show Commute c x from (mem_center_iff.mp central x).symm).mul_pow]
      unfold c
      rw [inv_mul_cancel_right,← show (MulAut.conj g x)^3 = (g*x*g⁻¹)^3 from rfl,
        ← map_pow,MulAut.conj_apply,mem_center_iff.mp cube g,mul_inv_cancel_right]
    by_contra h
    apply na
    apply IsMulCommutative.of_comm
    intro a b
    have pow : c.val^3 = 1 := by
      change G.subtype c ^ 3 = 1
      rw [← map_pow,cp,map_one]
    have cm (y : G) : Commute y c := mem_center_iff.mp central y
    exact Subtype.ext (sl3ThreeCentralizer pow h ((cm a).map G.subtype) ((cm b).map G.subtype)).eq
  obtain ⟨g,ne⟩ : ∃ g : G, g*x ≠ x*g := by
    by_contra! h
    exact nz (mem_center_iff.mpr h)
  let c := g*x*g⁻¹*x⁻¹
  have eq : g.val*x.val*g.val⁻¹ = c.val*x.val :=
    congrArg G.subtype (show g*x*g⁻¹ = c*x by unfold c; rw [inv_mul_cancel_right])
  have nc : c.val ≠ 1 := by
    intro e
    rw [e,one_mul] at eq
    exact ne (Subtype.ext (mul_inv_eq_iff_eq_mul.mp eq))
  have tr := sl3TwistedTrace (sc g) nc eq
  refine ⟨x,fun h => ne (Subtype.ext (mem_center_iff.mp h g.val)),?_,tr,?_⟩
  · have nc2 : c.val^2 ≠ 1 := by
      intro h
      have := sl3FiniteCard sl3Center_card (by decide)
      have d := sl3Center.orderOf_dvd_natCard (sc g)
      rw [sl3Center_card] at d
      exact nc (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 3 2)
        d (orderOf_dvd_iff_pow_eq_one.mpr h)))
    have e : g.val*x.val^2*g.val⁻¹ = c.val^2*x.val^2 := by
      change MulAut.conj g.val (x.val^2) = _
      rw [map_pow,MulAut.conj_apply,eq,
        (show Commute c.val x.val from (mem_center_iff.mp (sc g) x.val).symm).mul_pow]
    exact Subtype.ext (sl3TraceCube (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨orderOf x,orderOf_pos x,congrArg G.subtype (pow_orderOf_eq_one x)⟩)
      tr (sl3TwistedTrace (sl3Center.pow_mem (sc g) 2) nc2 e))
  rw [index_centralizer_eq_ncard]
  apply le_trans _ sl3Center_card.le
  change _ ≤ Nat.card (sl3Center : Set SL3C)
  rw [Nat.card_coe_set_eq]
  have := sl3FiniteCard sl3Center_card (by decide)
  apply Set.ncard_le_ncard_of_injOn (fun b : G => (b*x⁻¹).val) _
    (G.subtype_injective.comp (mul_left_injective _)).injOn
  intro b hb
  obtain ⟨a,rfl⟩ := isConj_iff.mp hb
  exact sc a

-- 非スカラーで三乗が1の元の中心化群は可換である。
omit [Finite G] in
theorem sl3CoreComm {x : G} (ns : x.val ∉ sl3Center) (p : x^3 = 1) :
    IsMulCommutative (centralizer ({x} : Set G)) := by
  apply IsMulCommutative.of_comm
  intro a b
  have m (g : centralizer ({x} : Set G)) : Commute g.val x :=
    mem_centralizer_singleton_iff.mp g.property
  have pow : x.val^3 = 1 := congrArg G.subtype p
  exact Subtype.ext (Subtype.ext (sl3ThreeCentralizer pow ns
    ((m a).map G.subtype) ((m b).map G.subtype)).eq)

-- 位数27の元を含まない3群の各元の位数は9を割る。
theorem sl3ThreeExponent (pg : IsPGroup 3 G) (no : ¬ sl3HasOrder G 27)
    (x : G) : x^9 = 1 := by
  obtain ⟨n,h⟩ := pg x
  obtain ⟨i,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr h)
  by_cases l : i ≤ 2
  · exact orderOf_dvd_iff_pow_eq_one.mp (e.symm ▸ (pow_dvd_pow 3 l : 3^i ∣ 9))
  have d : 27 ∣ orderOf x := by rw [e]; exact pow_dvd_pow 3 (by omega : 3 ≤ i)
  let y := x^(orderOf x / 27)
  exact (no ⟨y.val,y.property,(orderOf_injective G.subtype G.subtype_injective y).trans
    (orderOf_pow_orderOf_div (orderOf_pos x).ne' d)⟩).elim

-- 可換部分の位数は高々81であり、元の3群の位数は高々243である。
theorem sl3ThreeSize (pg : IsPGroup 3 G) (no : ¬ sl3HasOrder G 27) :
    Nat.card G ≤ 243 := by
  have exp := sl3ThreeExponent pg no
  by_cases ab : IsMulCommutative G
  · have h (x : SL3C) (hx : x ∈ G) : x^9 = 1 := by
      change G.subtype ⟨x,hx⟩ ^ 9 = 1
      rw [← map_pow,exp,map_one]
    exact (sl3DiagonalRank (n:=9) ab h).trans (by decide)
  obtain ⟨x,ns,p,_,i⟩ := sl3ThreeCore pg ab
  let C := centralizer ({x} : Set G)
  have : IsMulCommutative C := sl3CoreComm ns p
  let K := C.map G.subtype
  have e : Nat.card K = Nat.card C := card_map_of_injective G.subtype_injective
  have := sl3FiniteCard e Nat.card_pos
  have b : Nat.card K ≤ 9*9 := by
    apply sl3DiagonalRank
    · apply IsMulCommutative.of_comm
      rintro ⟨_,⟨a,ha,rfl⟩⟩ ⟨_,⟨b,hb,rfl⟩⟩
      exact Subtype.ext (congrArg (G.subtype.comp C.subtype)
        (mul_comm' (⟨a,ha⟩ : C) ⟨b,hb⟩))
    rintro _ ⟨y,_,rfl⟩
    rw [← map_pow,exp,map_one]
  rw [e] at b
  rw [← C.index_mul_card]
  exact Nat.mul_le_mul i b

-- 群の位数が729の倍数であれば位数27の元が存在する。
theorem sl3Order27Of729 (d : 729 ∣ Nat.card G) : sl3HasOrder G 27 := by
  obtain ⟨H,c,le⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_three G
    (show 3^6 ∣ Nat.card G from d)
  have := sl3FiniteCard c (by decide)
  by_contra no
  have b := sl3ThreeSize (IsPGroup.of_card c)
    (fun ⟨x,hx,o⟩ => no ⟨x,le hx,o⟩)
  omega
end
