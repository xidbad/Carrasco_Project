import SL3.Section3_4.ThreeDensity

/-! 位数の3部分が243である場合の素因数の評価。 -/
open Subgroup
open scoped Classical
noncomputable section
variable {G : Subgroup SL3C} [Finite G] {p : ℕ} [Fact p.Prime]

-- 位数243の部分群から、中心化群の位数が81の倍数になる元を選ぶ。
theorem sl3CoreOf243 (d : 243 ∣ Nat.card G) (no : ¬ sl3HasOrder G 27) :
    ∃ x : G, x.val ∉ sl3Center ∧ x^3 = 1 ∧ x.val.val.trace = 0 ∧
      81 ∣ Nat.card (centralizer ({x} : Set G)) := by
  obtain ⟨H,c,le⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_three G
    (show 3^5 ∣ Nat.card G from d)
  have := sl3FiniteCard c (by decide)
  have pg := IsPGroup.of_card c
  have exp := sl3ThreeExponent pg (fun ⟨x,hx,o⟩ => no ⟨x,le hx,o⟩)
  have na : ¬ IsMulCommutative H := by
    intro ab
    have h (x : SL3C) (hx : x ∈ H) : x^9 = 1 := by
      change H.subtype ⟨x,hx⟩ ^ 9 = 1
      rw [← map_pow,exp,map_one]
    have t := sl3DiagonalRank (n:=9) ab h
    omega
  obtain ⟨x,ns,o,tr,i⟩ := sl3ThreeCore pg na
  let f := inclusion le
  refine ⟨f x,ns,by rw [← map_pow,o,map_one],tr,?_⟩
  let A := centralizer ({x} : Set H)
  have a : 81 ∣ Nat.card A := by
    have t := A.index_mul_card
    rw [c] at t
    change A.index ≤ 3 at i
    interval_cases A.index <;> omega
  have sub : A.map f ≤ centralizer ({f x} : Set G) := by
    rintro _ ⟨y,hy,rfl⟩
    exact mem_centralizer_singleton_iff.mpr ((mem_centralizer_singleton_iff.mp hy).map f)
  have b := card_dvd_of_le sub
  rw [card_map_of_injective (inclusion_injective le)] at b
  exact a.trans b

-- 位数27の元がないとき、群の位数の3以外の部分を指数に取れば九乗が1になる。
theorem sl3CofactorExponent (no : ¬ sl3HasOrder G 27) {m : ℕ} (e : Nat.card G = 243*m)
    (y : G) : (y^(3*m))^3 = 1 := by
  have h : (y^m)^243 = 1 := by
    rw [← pow_mul,mul_comm,← e]; exact pow_card_eq_one'
  obtain ⟨i,_,t⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    (show orderOf (y^m) ∣ 3^5 from orderOf_dvd_iff_pow_eq_one.mpr h)
  rw [mul_comm 3 m,pow_mul,← pow_mul]
  by_cases b : i ≤ 2
  · apply orderOf_dvd_iff_pow_eq_one.mp
    rw [t]; exact pow_dvd_pow 3 b
  have d : 27 ∣ orderOf (y^m) := by rw [t]; exact pow_dvd_pow 3 (by omega : 3 ≤ i)
  let x := (y^m)^(orderOf (y^m) / 27)
  exact (no ⟨x.val,x.property,(orderOf_injective G.subtype G.subtype_injective x).trans
    (orderOf_pow_orderOf_div (orderOf_pos _).ne' d)⟩).elim

-- 位数が81の倍数の可換部分群が大きな素因数を持つとシロー部分群の個数が24を割ってしまう。
theorem sl3ThreeNoLarge (hp : sl3Primitive G) (two : ¬ 16 ∣ Nat.card G)
    (no : ¬ sl3HasOrder G 27) (big : 7 < p) (C : Subgroup G) [IsMulCommutative C]
    (d : 81 ∣ Nat.card C) : ¬ p ∣ Nat.card C := by
  intro h
  have dp := h.trans C.card_subgroup_dvd_card
  obtain ⟨x,o⟩ := exists_prime_orderOf_dvd_card' p h
  have ox := (orderOf_injective C.subtype C.subtype_injective x).trans o
  obtain ⟨P,l⟩ := (IsPGroup.of_card (show Nat.card (zpowers x.val) = p^1 by
    rw [pow_one]; exact (Nat.card_zpowers _).trans ox)).exists_le_sylow
  let v := Nat.card (Sylow p G)
  have hv : 1 < v := by
    unfold v
    rw [P.card_eq_index_normalizer]
    exact one_lt_index_of_ne_top (fun e => sl3PrimeSylowNotNormal hp (by omega) dp P
      (normalizer_eq_top_iff.mp e))
  have reg : sl3RegularPrime G p := sl3RegularOfDistinct (Fact.out : p.Prime).pos
    (sl3PrimeDistinct hp Fact.out (by omega : 5 ≤ p))
  have pv : p ∣ v-1 := (P.dvd_card_of_dvd_card dp).trans (sl3RegularCount reg P)
  have t : (Nat.card G).factorization 3 ≤ 5 := Nat.le_of_lt_succ
    (lt_of_not_ge (mt (Nat.prime_three.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr
      (fun b => no (sl3Order27Of729 b))))
  have total := sl3SharedOrder hp (by omega : 5 ≤ p) dp two t
  have sub : C ≤ normalizer (P : Set G) := by
    apply le_trans _ (centralizer_le_normalizer _)
    intro g hg
    exact sl3CentralOfRegular reg P (l (mem_zpowers _)) ox
      (congrArg C.subtype (mul_comm' (⟨g,hg⟩ : C) x))
  have mul : 81*v ∣ Nat.card G := by
    unfold v
    rw [P.card_eq_index_normalizer]
    exact (Nat.mul_dvd_mul_right (d.trans (card_dvd_of_le sub)) _).trans
      (normalizer (P : Set G)).card_mul_index.dvd
  have co : v.Coprime (v-1) := (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
  have dv : v ∣ 24 := co.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 81)
    (by rw [← mul_assoc]; exact mul.trans total))
  exact sl3SmallPrimeCount hv (dv.trans (by decide)) pv (sl3LargePrimeMod hp big dp) big

-- 243が群の位数を割る場合にも、大きな素数の重みと3部分の重みは両立しない。
theorem sl3PrimeBound243 (hp : sl3Primitive G) (two : ¬ 16 ∣ Nat.card G)
    (no : ¬ sl3HasOrder G 27) (d : 243 ∣ Nat.card G) (dp : p ∣ Nat.card G) : p ≤ 7 := by
  by_contra! big
  have pr := (Fact.out : p.Prime)
  have mod := sl3LargePrimeMod hp big dp
  have hi : 12 < p := by by_contra! a; interval_cases p <;> contradiction
  obtain ⟨x,ns,o,tr,dc⟩ := sl3CoreOf243 d no
  let C := centralizer ({x} : Set G)
  have : IsMulCommutative C := sl3CoreComm ns o
  have nd := sl3ThreeNoLarge hp two no big C dc
  obtain ⟨m,e⟩ := d
  have co : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr (fun a =>
    no (sl3Order27Of729 (by rw [e]; exact Nat.mul_dvd_mul_left 243 a)))
  let := Fintype.ofFinite G
  have lower := sl3ThreeDensity x ns o tr C rfl dc co (sl3CofactorExponent no e) nd
  have total := sl3TraceTotal hp.1
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y : G => p ∣ orderOf y)] at total
  have u : 4*sl3PrimeWeight G p ≤ 3*(Nat.card G : ℝ) := by
    unfold sl3PrimeWeight
    linarith only [total,lower]
  have reg : sl3RegularPrime G p := sl3RegularOfDistinct pr.pos
    (sl3PrimeDistinct hp pr (by omega))
  have b := sl3WeightedDensity reg dp (by omega) 3 (fun P => by
    have := sl3PrimeCyclic hp (by omega : 5 ≤ p) P.toSubgroup P.isPGroup
    exact sl3PrimeActionBound P dp)
  have pos : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have l : (12 : ℝ) < p := by exact_mod_cast hi
  push_cast at b
  linarith only [b,mul_lt_mul_of_pos_right l pos,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg p)]

-- 中心を含む有限原始群では、16が位数を割らず位数27の元がなければ、全素因数は7以下である。
theorem sl3CenterPrimeOfNo27 (hp : sl3Primitive G) (z : sl3Center ≤ G)
    (two : ¬ 16 ∣ Nat.card G) (no : ¬ sl3HasOrder G 27) (dp : p ∣ Nat.card G) : p ≤ 7 := by
  by_cases d : 243 ∣ Nat.card G
  · exact sl3PrimeBound243 hp two no d dp
  exact sl3CenterPrimeBound hp z two d dp
end
