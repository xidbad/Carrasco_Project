import SL3.Section3_4.TraceDensity

/-! 素数が7より大きければ、正規化群の作用とシロー部分群の個数を同時に制限できる。 -/
open Subgroup
noncomputable section
variable {G : Subgroup SL3C} [Finite G] {p : ℕ} [Fact p.Prime]

-- 巡回シロー部分群の正規化群による共役作用の位数は p−1 を割る。
theorem sl3PrimeActionDvd (hp : sl3Primitive G) (big : 5 ≤ p) (d : p ∣ Nat.card G)
    (P : Sylow p G) :
    (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) ∣ p-1 := by
  have pr := (Fact.out : p.Prime)
  let H := P.toSubgroup
  let C := centralizer (P : Set G)
  let N := normalizer (P : Set G)
  have : IsCyclic H := sl3PrimeCyclic hp big H P.isPGroup
  have sub : H ≤ C := fun g hg => mem_centralizer_iff.mpr fun a ha =>
    congrArg Subtype.val (mul_comm' (⟨a,ha⟩ : H) ⟨g,hg⟩)
  have no : ¬ p ∣ C.relIndex N := fun t => P.not_dvd_index
    (t.trans ((relIndex_dvd_of_le_left N sub).trans (relIndex_dvd_index_of_le le_normalizer)))
  obtain ⟨k,hk⟩ := P.isPGroup.exists_card_eq
  have pos : 0 < k := by
    have e := P.dvd_card_of_dvd_card d
    by_contra! a
    rw [hk,show k = 0 by omega,pow_zero] at e
    exact pr.not_dvd_one e
  have key := Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective H.normalizerMonoidHom)
  rw [normalizerMonoidHom_ker,← index,← relIndex,IsCyclic.card_mulAut,
    show Nat.card H = p^k from hk,Nat.totient_prime_pow pr pos] at key
  exact ((pr.coprime_iff_not_dvd.mpr no).symm.pow_right (k-1)).dvd_of_dvd_mul_left key

-- p > 7 の場合、共役作用の位数が2以下なら指標の直交関係に反する。
theorem sl3LargePrimeAction (hp : sl3Primitive G) (big : 7 < p) (d : p ∣ Nat.card G) :
    ∃ P : Sylow p G, (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) = 3 := by
  let := Fintype.ofFinite G
  have pr := (Fact.out : p.Prime)
  have l : 10 ≤ p := by by_contra! h; interval_cases p <;> contradiction
  have r : sl3RegularPrime G p := sl3RegularOfDistinct pr.pos (sl3PrimeDistinct hp pr (by omega))
  by_contra bad
  have b (P : Sylow p G) :
      (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) ≤ 2 := by
    have := sl3PrimeCyclic hp (by omega : 5 ≤ p) P.toSubgroup P.isPGroup
    have a := sl3PrimeActionBound P d
    have ne : (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) ≠ 3 := fun e => bad ⟨P,e⟩
    omega
  have t := sl3WeightedDensity r d (by omega) 2 b
  have u : sl3PrimeWeight G p ≤ (Nat.card G : ℝ) := by
    rw [← sl3TraceTotal hp.1]
    exact sl3SumEmbed (fun x : {x : G // p ∣ orderOf x} => x.val) Subtype.val_injective
      sl3TraceWeight (fun x => (sl3TraceRange x).1)
  have pos : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have h : (9 : ℝ) < p := by exact_mod_cast (show 9 < p by omega)
  push_cast at t
  linarith only [t,mul_lt_mul_of_pos_right h pos,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg p)]

-- 作用の位数が3なので、7を超える素因数は3で割ると1余る。
theorem sl3LargePrimeMod (hp : sl3Primitive G) (big : 7 < p) (d : p ∣ Nat.card G) :
    3 ∣ p-1 := by
  obtain ⟨P,e⟩ := sl3LargePrimeAction hp big d
  exact e.symm.dvd.trans (sl3PrimeActionDvd hp (by omega) d P)

-- 5以上の素因数についてシロー部分群の個数 v は共通で、それぞれの素数冪は v−1 を割る。
theorem sl3SharedPrimePower (hp : sl3Primitive G) (big : 5 ≤ p) (d : p ∣ Nat.card G)
    (q : ℕ) (pr : q.Prime) (l : 5 ≤ q) (e : q ∣ Nat.card G) :
    q^(Nat.card G).factorization q ∣ Nat.card (Sylow p G)-1 := by
  have : Fact q.Prime := ⟨pr⟩
  obtain ⟨x,a,b⟩ := sl3PrimeWeightOverlap hp big l d e
  have r : sl3RegularPrime G p := sl3RegularOfDistinct (Fact.out : p.Prime).pos
    (sl3PrimeDistinct hp Fact.out big)
  have s : sl3RegularPrime G q := sl3RegularOfDistinct pr.pos (sl3PrimeDistinct hp pr l)
  let Q : Sylow q G := Classical.arbitrary _
  rw [sl3CommonOrderCount r s x a b]
  exact (Q.pow_dvd_card_of_pow_dvd_card
    ((pr.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr le_rfl)).trans (sl3RegularCount s Q)

-- 2部分と3部分を取り除いた群の位数はシロー p 部分群の個数から1を引いた数を割る。
theorem sl3SharedOrder (hp : sl3Primitive G) (big : 5 ≤ p) (d : p ∣ Nat.card G)
    (two : ¬ 16 ∣ Nat.card G) {i : ℕ} (three : (Nat.card G).factorization 3 ≤ i) :
    Nat.card G ∣ 8*3^i*(Nat.card (Sylow p G)-1) := by
  let P : Sylow p G := Classical.arbitrary _
  have lo : 1 < Nat.card (Sylow p G) := by
    rw [P.card_eq_index_normalizer]
    exact one_lt_index_of_ne_top (fun e => sl3PrimeSylowNotNormal hp big d P
      (normalizer_eq_top_iff.mp e))
  have nz : 8*3^i*(Nat.card (Sylow p G)-1) ≠ 0 :=
    mul_ne_zero (by positivity) (by omega)
  apply (Nat.factorization_le_iff_dvd Nat.card_pos.ne' nz).mp
  intro q
  by_cases pr : q.Prime
  · by_cases e : q ∣ Nat.card G
    · apply (pr.pow_dvd_iff_le_factorization nz).mp
      rcases (show q = 2 ∨ q = 3 ∨ 5 ≤ q by
        by_cases h : 5 ≤ q
        · exact .inr (.inr h)
        push Not at h
        interval_cases q <;> first | decide | contradiction) with rfl|rfl|h
      · have l : (Nat.card G).factorization 2 ≤ 3 := Nat.le_of_lt_succ
          (lt_of_not_ge (mt (Nat.prime_two.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr two))
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 2 l) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 3 three) _) _
      exact dvd_mul_of_dvd_right (sl3SharedPrimePower hp big d q pr h e) _
    rw [Nat.factorization_eq_zero_of_not_dvd e]; exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ pr]; exact Nat.zero_le _

-- 個数 v が72の約数なら、v−1 は3で割って1余る7より大きな素数を因子にもたない。
set_option maxHeartbeats 1000000 in
theorem sl3SmallPrimeCount {v : ℕ} (lo : 1 < v) (d : v ∣ 72)
    (h : p ∣ v-1) (m : 3 ∣ p-1) (big : 7 < p) : False := by
  have pr := (Fact.out : p.Prime)
  have a := Nat.le_of_dvd (by decide : 0 < 72) d
  have b := Nat.le_of_dvd (show 0 < v-1 by omega) h
  have tab : ∀ i : Fin 73, 1 < i.val → i.val ∣ 72 → ∀ j : Fin 73,
      7 < j.val → 3 ∣ j.val-1 → j.val.Prime → ¬ j.val ∣ i.val-1 := by decide
  exact tab ⟨v,by omega⟩ lo d ⟨p,by omega⟩ big m pr h

-- u がシロー3部分群の個数、v が5以上の素数に共通する個数のとき、
-- u と v の合同条件から v が72の約数であることを導く。
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem sl3JointCount72 {u v i : ℕ} (hu : 4 < u) (hv : 4 < v)
    (du : u ∣ 4*(v-1)) (dv : v ∣ 8*3^i) (ru : 3^i ∣ u-1) : v ∣ 72 := by
  have small := sl3CountsSmallGeneral (x:=4) (y:=8) (b:=v-1) (by decide) hu hv du dv ru dvd_rfl
  have l := Nat.le_of_dvd (show 0 < u-1 by omega) ru
  have e := Nat.le_of_dvd (show 0 < 8*3^i by positivity) dv
  have hi : v ≤ 512 := by omega
  obtain ⟨k,hk,t,ht,eq⟩ := sl3SplitPower Nat.prime_three dv
  have a := Nat.le_of_dvd (by decide : 0 < 8) ht
  have hk' : k < 6 := by
    by_contra! h
    have b := Nat.le_of_dvd (show 0 < v by omega) (show 3^k ∣ v by rw [eq]; exact dvd_mul_left _ _)
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h
    norm_num at this; omega
  obtain ⟨j,hj⟩ := (pow_dvd_pow 3 hk).trans ru
  have uj : u = 3^k*j+1 := by omega
  have lj := Nat.le_of_dvd (show 0 < 4*(v-1) by omega) du
  have bj : j < 33 := by
    have b : v ≤ 8*3^k := by rw [eq]; exact Nat.mul_le_mul_right _ a
    by_contra! h
    have r := Nat.mul_le_mul_left (3^k) h
    omega
  have tab : ∀ k : Fin 6, ∀ t : Fin 9, t.val ∣ 8 → 4 < t.val*3^k.val →
      ∀ j : Fin 33, 4 < 3^k.val*j.val+1 → 3^k.val*j.val+1 ∣ 4*(t.val*3^k.val-1) →
        t.val*3^k.val ∣ 72 := by decide
  rw [uj] at hu du
  rw [eq] at hv du ⊢
  exact tab ⟨k,hk'⟩ ⟨t,by omega⟩ ht hv ⟨j,bj⟩ hu du

-- スカラーを含まない完全単純原始群で、16が位数を割らなければ素因数は7以下である。
theorem sl3SimplePrimeBound [IsSimpleGroup G] [Group.IsPerfect G]
    (hp : sl3Primitive G) (z : sl3Scalars G = ⊥) (two : ¬ 16 ∣ Nat.card G)
    (d : p ∣ Nat.card G) : p ≤ 7 := by
  by_contra! big
  let P : Sylow p G := Classical.arbitrary _
  let Q : Sylow 3 G := Classical.arbitrary _
  let v := Nat.card (Sylow p G)
  let u := Nat.card (Sylow 3 G)
  let i := (Nat.card G).factorization 3
  have hv : 4 < v := (sl3SylowFilter d P).1
  have r := sl3RegularCount (sl3RegularOfDistinct (Fact.out : p.Prime).pos
    (sl3PrimeDistinct hp Fact.out (by omega : 5 ≤ p))) P
  have pv : p ∣ v-1 := (P.dvd_card_of_dvd_card d).trans r
  have total : Nat.card G ∣ 8*3^i*(v-1) := sl3SharedOrder hp (by omega : 5 ≤ p) d two le_rfl
  have co : v.Coprime (v-1) := (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
  have dv : v ∣ 8*3^i := co.dvd_of_dvd_mul_right
    ((P.card_dvd_index.trans P.toSubgroup.index_dvd_card).trans total)
  apply sl3SmallPrimeCount (by omega : 1 < v) _ pv (sl3LargePrimeMod hp big d) big
  by_cases t : 3 ∣ Nat.card G
  · have hu : 4 < u := (sl3SylowFilter t Q).1
    have l : 3^i ∣ Nat.card Q.toSubgroup :=
      Q.pow_dvd_card_of_pow_dvd_card ((Nat.prime_three.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr le_rfl)
    have ru : 3^i ∣ u-1 := l.trans (sl3ThreeCount z Q)
    have b := (index_dvd_of_le (sl3ThreeLe z Q)).trans
      (show Q.toSubgroup.index ∣ 8*(v-1) by
        apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 3^i by positivity)
        rw [mul_left_comm,← mul_assoc]
        exact ((Nat.mul_dvd_mul_right l _).trans Q.toSubgroup.card_mul_index.dvd).trans total)
    rw [sl3ThreeCentralIndex z t] at b
    have du : u ∣ 4*(v-1) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      (by rw [← mul_assoc]; exact b)
    exact sl3JointCount72 hu hv du dv ru
  have e : i = 0 := Nat.factorization_eq_zero_of_not_dvd t
  rw [e,pow_zero,mul_one] at dv
  exact dv.trans (by decide)

-- 中心を含む場合は中心化群の位数とその正規化群内の指数がともに3の倍数なので、
-- 243と16が位数を割らなければ
-- シロー部分群の個数が72を割り、7より大きな素因数は現れない。
theorem sl3CenterPrimeBound (hp : sl3Primitive G) (z : sl3Center ≤ G)
    (two : ¬ 16 ∣ Nat.card G) (three : ¬ 243 ∣ Nat.card G)
    (d : p ∣ Nat.card G) : p ≤ 7 := by
  by_contra! big
  obtain ⟨P,act⟩ := sl3LargePrimeAction hp big d
  let v := Nat.card (Sylow p G)
  have hv : 1 < v := by
    unfold v
    rw [P.card_eq_index_normalizer]
    exact one_lt_index_of_ne_top (fun e => sl3PrimeSylowNotNormal hp (by omega) d P
      (normalizer_eq_top_iff.mp e))
  have r := sl3RegularCount (sl3RegularOfDistinct (Fact.out : p.Prime).pos
    (sl3PrimeDistinct hp Fact.out (by omega : 5 ≤ p))) P
  have pv : p ∣ v-1 := (P.dvd_card_of_dvd_card d).trans r
  have t : (Nat.card G).factorization 3 ≤ 4 := Nat.le_of_lt_succ
    (lt_of_not_ge (mt (Nat.prime_three.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr three))
  have total : Nat.card G ∣ 8*3^4*(v-1) := sl3SharedOrder hp (by omega : 5 ≤ p) d two t
  have sub : sl3Scalars G ≤ centralizer (P : Set G) := by
    intro g hg
    exact mem_centralizer_iff.mpr fun a _ =>
      Subtype.ext (mem_center_iff.mp (show g.val ∈ sl3Center from hg) a.val)
  have c := card_dvd_of_le sub
  rw [Nat.card_congr (subgroupOfEquivOfLe z).toEquiv,sl3Center_card] at c
  have mul : 9*v ∣ Nat.card G := by
    have e := (centralizer (P : Set G)).card_mul_index
    rw [← relIndex_mul_index (centralizer_le_normalizer (P : Set G)),act,
      ← P.card_eq_index_normalizer,← mul_assoc] at e
    exact (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right c 3) v).trans e.dvd
  have co : v.Coprime (v-1) := (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
  have dv : v ∣ 72 := co.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9)
    (by rw [← mul_assoc]; exact mul.trans total))
  exact sl3SmallPrimeCount hv dv pv (sl3LargePrimeMod hp big d) big
end
