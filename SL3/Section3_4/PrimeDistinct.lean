import SL3.Section3_4.FiveDistinct
import SL3.Section3_4.SevenSylow

/-! 原始群の5以上の素数に対応する部分群の巡回性。 -/
open Matrix MatrixGroups Subgroup
noncomputable section

-- 四元数群で位数が4を超える元は巡回部分群に属する。
theorem sl3QuaternionLong {n : ℕ} [NeZero n] (x : QuaternionGroup n) (h : 4 < orderOf x) :
    ∃ i, x = QuaternionGroup.a i := by
  cases x with
  | a i => exact ⟨i,rfl⟩
  | xa i => rw [QuaternionGroup.orderOf_xa] at h; omega

-- SL(2,ℂ) の有限部分群では5を超える同一素数位数の二元は可換である。
theorem sl3BinaryLargePrime (K : Subgroup SL(2, ℂ)) [Finite K] {p : ℕ} (pr : p.Prime)
    (big : 5 < p) (x y : K) (hx : x^p = 1) (hy : y^p = 1) : x*y = y*x := by
  have : Fact p.Prime := ⟨pr⟩
  by_cases nx : x = 1
  · rw [nx,one_mul,mul_one]
  by_cases ny : y = 1
  · rw [ny,one_mul,mul_one]
  have ox : orderOf x = p := orderOf_eq_prime hx nx
  have oy : orderOf y = p := orderOf_eq_prime hy ny
  have d : p ∣ Nat.card K := ox ▸ orderOf_dvd_natCard x
  have bad (a : p ∣ 240) : False := by
    rw [show 240 = 2^4*3*5 by decide,pr.dvd_mul,pr.dvd_mul] at a
    rcases a with ((a|a)|a)
    · have := Nat.le_of_dvd (by decide : 0 < 2) (pr.dvd_of_dvd_pow a); omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) a; omega
    have := Nat.le_of_dvd (by decide : 0 < 5) a; omega
  rcases theorem_3_iso K with ⟨n,_,⟨e⟩⟩|⟨n,hn,⟨e⟩⟩|⟨e⟩|⟨e⟩|⟨e⟩
  · apply e.injective
    rw [map_mul,map_mul]
    have : IsCyclic (cyclicSubgroup n) := Subgroup.isCyclic_zpowers _
    exact mul_comm' _ _
  · have : NeZero n := ⟨by omega⟩
    obtain ⟨f⟩ := dicyclic_iso n
    let j := e.trans f.symm
    have lo (g : K) (o : orderOf g = p) : 4 < orderOf (j g) := by
      change 4 < orderOf (j.toMonoidHom g)
      rw [orderOf_injective _ j.injective,o]; omega
    obtain ⟨i,u⟩ := sl3QuaternionLong (j x) (lo x ox)
    obtain ⟨k,v⟩ := sl3QuaternionLong (j y) (lo y oy)
    apply j.injective
    rw [map_mul,map_mul,u,v,QuaternionGroup.a_mul_a,QuaternionGroup.a_mul_a,add_comm]
  · obtain ⟨e⟩ := e
    rw [Nat.card_congr e.toEquiv,← BT24_matrices,card_map_of_injective BD4n_faithful,
      BT24_cardinality] at d
    exact (bad (d.trans (by decide))).elim
  · obtain ⟨e⟩ := e
    rw [Nat.card_congr e.toEquiv,← BO48_matrices,card_map_of_injective BD4n_faithful,
      BO48_cardinality] at d
    exact (bad (d.trans (by decide))).elim
  obtain ⟨e⟩ := e
  rw [Nat.card_congr e.toEquiv,← BI120_matrices,card_map_of_injective BD4n_faithful,
    BI120_cardinality] at d
  exact (bad (d.trans (by decide))).elim

variable {G : Subgroup SL3C} [Finite G] {p : ℕ}

-- 定理38を5以上の任意の素数に拡張する。
theorem sl3PrimeDistinct (hp : sl3Primitive G) (pr : p.Prime) (big : 5 ≤ p) :
    ¬ sl3TwoMultipliers G p := by
  rcases big.eq_or_lt with e|l
  · subst p; exact sl3Theorem38Five hp
  have ns : ¬ p / p.gcd 2 ∣ 3 := by
    have co := pr.coprime_iff_not_dvd.mpr (show ¬ p ∣ 2 from
      fun a => by have := Nat.le_of_dvd (by decide : 0 < 2) a; omega)
    rw [co.gcd_eq_one,Nat.div_one]
    intro a
    have := Nat.le_of_dvd (by decide : 0 < 3) a
    omega
  intro m
  obtain ⟨_,H,fin,_,X,hX,Y,hY,u,v,_,ne⟩ := sl3PowerBlock hp m 2 ns (by decide)
  have := sl3BinaryPreimageFinite H
  obtain ⟨g,a,c,nc,e⟩ := sl3LiftPower X hX u
  obtain ⟨h,b,d,nd,f⟩ := sl3LiftPower Y hY v
  exact sl3LiftNoncomm nc nd e f 2 (ne 2 (by decide) ns)
    (sl3BinaryLargePrime _ pr l (g^2) (h^2) (by rw [← pow_mul,a]) (by rw [← pow_mul,b]))

-- p が5以上なら、任意の p 部分群は二つの固有値の比で複素数の乗法群に埋め込める。
theorem sl3PrimeCyclic [Fact p.Prime] (hp : sl3Primitive G) (big : 5 ≤ p)
    (P : Subgroup G) (h : IsPGroup p P) : IsCyclic P := by
  have no := sl3PrimeDistinct hp Fact.out big
  have := sl3RegularAbelian (sl3RegularOfDistinct (by omega : 0 < p) no) P h
  let K := P.map G.subtype
  have : Finite K := Set.finite_coe_iff.mpr ((Set.toFinite (P : Set G)).image G.subtype)
  have c : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact congrArg (G.subtype.comp P.subtype) (mul_comm' (⟨a,ha⟩ : P) ⟨b,hb⟩)
  obtain ⟨A,u⟩ := sl3SimultaneousDiagonal c
  let f := (MulAut.conj A).toMonoidHom.comp (G.subtype.comp P.subtype)
  choose a ha using fun x : P => u _ (show G.subtype x.val ∈ K from mem_map_of_mem _ x.property)
  have diag (x : P) : (f x).val = diagonal (a x) := ha x
  have one : a 1 = fun _ => 1 := by
    have e := diag 1
    rw [map_one,SpecialLinearGroup.coe_one] at e
    funext i
    simpa using congrFun (congrFun e.symm i) i
  have mul (x y : P) : a (x*y) = a x * a y := by
    have e := diag (x*y)
    rw [map_mul,SpecialLinearGroup.coe_mul,diag,diag,diagonal_mul_diagonal] at e
    funext i
    simpa using congrFun (congrFun e.symm i) i
  let χ : P →* ℂ := {
    toFun x := a x 0 / a x 1
    map_one' := by simp [one]
    map_mul' x y := by rw [mul,Pi.mul_apply,Pi.mul_apply,mul_div_mul_comm] }
  apply isCyclic_of_injective_ringHom χ
  rw [← MonoidHom.ker_eq_bot_iff]
  by_contra bad
  have : Nontrivial χ.ker := Finite.one_lt_card_iff_nontrivial.mp
    (χ.ker.one_lt_card_iff_ne_bot.mpr bad)
  obtain ⟨x,o⟩ := sl3OrderPrimeIn (h.to_subgroup χ.ker)
  have e : a x.val 0 = a x.val 1 := (div_eq_one_iff_eq (by
    intro eq
    have t : a x.val 0 / a x.val 1 = 1 := x.property
    rw [eq,div_zero] at t; exact zero_ne_one t)).mp x.property
  let j := G.subtype.comp (P.subtype.comp χ.ker.subtype)
  have inj : Function.Injective j := G.subtype_injective.comp
    (P.subtype_injective.comp χ.ker.subtype_injective)
  apply no
  refine ⟨j x,x.val.val.property,(orderOf_injective j inj x).trans o,A,
    a x.val 0,a x.val 2,?_⟩
  change (f x.val).val = _
  rw [diag]
  congr 1
  funext i
  fin_cases i <;> first | rfl | exact e.symm

-- 原始群のシロー p 部分群は、p が5以上で群の位数を割るなら正規にならない。
theorem sl3PrimeSylowNotNormal [Fact p.Prime] (hp : sl3Primitive G) (big : 5 ≤ p)
    (d : p ∣ Nat.card G) (P : Sylow p G) : ¬ P.toSubgroup.Normal := by
  intro norm
  have := sl3PrimeCyclic hp big P.toSubgroup P.isPGroup
  obtain ⟨x,o⟩ := exists_prime_orderOf_dvd_card' p (P.dvd_card_of_dvd_card d)
  have ord := (orderOf_injective (G.subtype.comp P.toSubgroup.subtype)
    (G.subtype_injective.comp P.toSubgroup.subtype_injective) x).trans o
  have ns : x.val.val ∉ sl3Center := sl3NoncentralOrder (by
    change ¬ orderOf ((G.subtype.comp P.toSubgroup.subtype) x) ∣ 3
    rw [ord]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega)
  obtain ⟨a,ha,b,hb,h⟩ := sl3MovingPair hp x.val.property ns
  let y (g : G) : P.toSubgroup := ⟨g*x.val*g⁻¹,norm.conj_mem x.val x.property g⟩
  exact h (congrArg (G.subtype.comp P.toSubgroup.subtype)
    (mul_comm' (y ⟨a,ha⟩) (y ⟨b,hb⟩)))

-- p 部分の位数が q 以上ならシロー部分群は少なくとも q+1 個あり、群の位数は q(q+1) 以上となる。
theorem sl3PrimePartLower (hp : sl3Primitive G) (pr : p.Prime) (big : 5 ≤ p)
    {a : ℕ} (ha : 0 < a) (d : p^a ∣ Nat.card G) :
    p^a * (p^a + 1) ≤ Nat.card G := by
  have : Fact p.Prime := ⟨pr⟩
  let P : Sylow p G := Classical.arbitrary _
  have h := sl3PrimeSylowNotNormal hp big ((dvd_pow_self p ha.ne').trans d) P
  have num : 1 < Nat.card (Sylow p G) := by
    rw [P.card_eq_index_normalizer]
    exact one_lt_index_of_ne_top (fun e => h (normalizer_eq_top_iff.mp e))
  have q := P.pow_dvd_card_of_pow_dvd_card d
  have u := sl3RegularCount (sl3RegularOfDistinct pr.pos (sl3PrimeDistinct hp pr big)) P
  have lo := Nat.le_of_dvd (show 0 < Nat.card (Sylow p G) - 1 by omega) (q.trans u)
  have hi := Nat.le_of_dvd P.toSubgroup.index_pos P.card_dvd_index
  exact (Nat.mul_le_mul (Nat.le_of_dvd Nat.card_pos q) (show p^a+1 ≤ P.toSubgroup.index by omega)).trans
    P.toSubgroup.card_mul_index.le
end
