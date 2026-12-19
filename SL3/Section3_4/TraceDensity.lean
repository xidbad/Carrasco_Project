import SL3.Section3_4.PrimeDensity
import SL3.Section3_4.TraceWeight

/-! 位数が素数 p で割り切れる元の指標の寄与を中心化群ごとに評価する。 -/
open Subgroup
noncomputable section
open scoped Classical
variable {G : Subgroup SL3C} {p : ℕ} [Fact p.Prime]

-- 可換部分群のうち位数が p の倍数の元に限っても、重みの総和は
-- 部分群の位数の 3 − 9/p 倍以上である。
theorem sl3AbelianTracePart [Finite G] (C : Subgroup G) [IsMulCommutative C] [Fintype C]
    (d : p ∣ Nat.card C) :
    (3*(p : ℝ)-9)*Nat.card C ≤
      p * ∑ x : {x : C // p ∣ orderOf x}, sl3TraceWeight x.val.val := by
  have u := sl3AbelianDensity d
  have e := Set.ncard_add_ncard_compl (sl3DivisibleElements C p)
  have lo : p * (sl3DivisibleElements C p)ᶜ.ncard ≤ Nat.card C := by
    have a := congrArg (p * ·) e
    rw [mul_add] at a
    rw [Nat.sub_mul,one_mul] at u
    omega
  have count : (p : ℝ) * Fintype.card {x : C // ¬ p ∣ orderOf x} ≤ Nat.card C := by
    rw [← Nat.card_eq_fintype_card]
    rw [← Nat.card_coe_set_eq] at lo
    exact_mod_cast lo
  have upper : ∑ x : {x : C // ¬ p ∣ orderOf x}, sl3TraceWeight x.val.val ≤
      Fintype.card {x : C // ¬ p ∣ orderOf x} * (9 : ℝ) := by
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun x (_ : x ∈ Finset.univ) =>
      (sl3TraceRange (x : {x : C // ¬ p ∣ orderOf x}).val.val).2))
  have total := sl3AbelianTrace C
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : C => p ∣ orderOf x)] at total
  have pos : (0 : ℝ) ≤ p := by positivity
  linarith only [mul_le_mul_of_nonneg_left total pos,mul_le_mul_of_nonneg_left upper pos,count]

-- 単射で移した非負の重みの総和は、移した先の総和以下である。
theorem sl3SumEmbed {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y)
    (inj : Function.Injective f) (w : Y → ℝ) (pos : ∀ y, 0 ≤ w y) :
    ∑ x, w (f x) ≤ ∑ y, w y := by
  rw [← Finset.sum_image inj.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => pos i)

-- 位数が p の倍数である元の重みを合計する。
def sl3PrimeWeight (G : Subgroup SL3C) [Fintype G] (p : ℕ) : ℝ :=
  ∑ x : {x : G // p ∣ orderOf x}, sl3TraceWeight x.val

-- 正規化群の作用の大きさ b を使って重みの下界を求める。
theorem sl3WeightedDensityOfPart [Fintype G] (r : sl3RegularPrime G p) (d : p ∣ Nat.card G)
    (k b : ℕ) (nonneg : 0 ≤ 3*(p : ℝ)-k)
    (part : ∀ P : Sylow p G, ∀ C : Subgroup G, C = centralizer (P : Set G) →
      [IsMulCommutative C] → [Fintype C] → p ∣ Nat.card C →
      (3*(p : ℝ)-k)*Nat.card C ≤ p * ∑ x : {x : C // p ∣ orderOf x}, sl3TraceWeight x.val.val)
    (bound : ∀ P : Sylow p G, (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) ≤ b) :
    (3*(p : ℝ)-k)*Nat.card G ≤ b*p*sl3PrimeWeight G p := by
  let := Fintype.ofFinite (Sylow p G)
  let m : ℝ := Nat.card (Sylow p G)
  let C (P : Sylow p G) := centralizer (P : Set G)
  let (P : Sylow p G) : Fintype (C P) := Fintype.ofFinite _
  let S (P : Sylow p G) := {x : C P // p ∣ orderOf x}
  have point (P : Sylow p G) : (3*(p : ℝ)-k)*Nat.card G ≤
      m*((b : ℝ)*p*(∑ x : S P, sl3TraceWeight x.val.val)) := by
    obtain ⟨x,o⟩ := exists_prime_orderOf_dvd_card' p (P.dvd_card_of_dvd_card d)
    have ox := (orderOf_injective P.toSubgroup.subtype P.toSubgroup.subtype_injective x).trans o
    have : IsMulCommutative (C P) := IsMulCommutative.of_comm fun a b => Subtype.ext
      (r ox (Commute.symm (mem_centralizer_iff.mp a.property _ x.property))
        (Commute.symm (mem_centralizer_iff.mp b.property _ x.property))).eq
    have dx : p ∣ Nat.card (C P) := ox.symm.dvd.trans ((C P).orderOf_dvd_natCard
      (sl3CentralOfRegular r P x.property ox (Commute.refl _)))
    have i : (C P).index ≤ b*Nat.card (Sylow p G) := by
      rw [← relIndex_mul_index (centralizer_le_normalizer (P : Set G)),← P.card_eq_index_normalizer]
      exact Nat.mul_le_mul_right _ (bound P)
    have im : ((C P).index : ℝ) ≤ b*m := by unfold m; exact_mod_cast i
    have pos : 0 ≤ (3*(p : ℝ)-k)*Nat.card (C P) :=
      mul_nonneg nonneg (by positivity)
    calc
      _ = ((C P).index : ℝ)*((3*(p : ℝ)-k)*Nat.card (C P)) := by
        rw [mul_left_comm,← Nat.cast_mul,(C P).index_mul_card]
      _ ≤ (b*m)*((p : ℝ)*(∑ x : S P, sl3TraceWeight x.val.val)) :=
        mul_le_mul im (part P (C P) rfl dx) pos (by unfold m; positivity)
      _ = _ := by ring
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun P _ => point P)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    ← Finset.mul_sum] at h
  have pos : 0 < m := by unfold m; exact_mod_cast (Nat.card_pos (α:=Sylow p G))
  have k : (∑ P : Sylow p G, ∑ x : S P, sl3TraceWeight x.val.val) ≤ sl3PrimeWeight G p := by
    let f : (Σ P, S P) → {x : G // p ∣ orderOf x} := sl3DensityMap p
    have v := sl3SumEmbed f (sl3DensityMapInjective r) (fun y => sl3TraceWeight y.val)
      (fun y => (sl3TraceRange y.val).1)
    rw [Fintype.sum_sigma] at v
    exact v
  exact (le_of_mul_le_mul_left h pos).trans (mul_le_mul_of_nonneg_left k (by positivity))

-- 正規化群の作用の大きさ b を使って重みの下界を求める。
theorem sl3WeightedDensity [Fintype G] (r : sl3RegularPrime G p) (d : p ∣ Nat.card G)
    (big : 3 ≤ p) (b : ℕ)
    (bound : ∀ P : Sylow p G, (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) ≤ b) :
    (3*(p : ℝ)-9)*Nat.card G ≤ b*p*sl3PrimeWeight G p := by
  have l : (3 : ℝ) ≤ p := by exact_mod_cast big
  simpa using sl3WeightedDensityOfPart r d 9 b (by push_cast; linarith)
    (fun _ C _ _ _ dx => by simpa using sl3AbelianTracePart C dx) bound

-- 5以上の素数 p が群の位数を割るなら、その倍数の位数をもつ元が重みの4/7以上を占める。
theorem sl3PrimeWeightLower [Fintype G] (hp : sl3Primitive G)
    (big : 5 ≤ p) (d : p ∣ Nat.card G) :
    4*(Nat.card G : ℝ) ≤ 7*sl3PrimeWeight G p := by
  have pr := (Fact.out : p.Prime)
  have r : sl3RegularPrime G p := sl3RegularOfDistinct pr.pos (sl3PrimeDistinct hp pr big)
  have pos : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  by_cases e : p = 5
  · subst p
    have t := sl3WeightedDensity r d (by decide) 2 (sl3FiveActionBound hp d)
    push_cast at t
    linarith
  have h : 7 ≤ p := by
    by_contra! a
    interval_cases p <;> contradiction
  have t := sl3WeightedDensity r d (by omega) 3 (fun P => by
    have := sl3PrimeCyclic hp big P.toSubgroup P.isPGroup
    exact sl3PrimeActionBound P d)
  have i : (7 : ℝ) ≤ p := by exact_mod_cast h
  have j := mul_le_mul_of_nonneg_right i pos.le
  push_cast at t
  apply le_of_mul_le_mul_left _ (show 0 < (p : ℝ) by linarith)
  linarith only [t,j]

-- 5以上の二つの素数に対応する集合は重みの総和から必ず交わる。
theorem sl3PrimeWeightOverlap [Finite G] {q : ℕ} [Fact q.Prime] (hp : sl3Primitive G)
    (bp : 5 ≤ p) (bq : 5 ≤ q) (dp : p ∣ Nat.card G) (dq : q ∣ Nat.card G) :
    ∃ x : G, p ∣ orderOf x ∧ q ∣ orderOf x := by
  let := Fintype.ofFinite G
  by_contra! bad
  let X := {x : G // p ∣ orderOf x}
  let Y := {x : G // q ∣ orderOf x}
  let f : X ⊕ Y → G := Sum.elim Subtype.val Subtype.val
  have inj : Function.Injective f := by
    refine Sum.elim_injective.mpr ⟨Subtype.val_injective,Subtype.val_injective,?_⟩
    intro a b e
    exact bad a.val a.property (by rw [e]; exact b.property)
  have t := sl3SumEmbed f inj sl3TraceWeight (fun x => (sl3TraceRange x).1)
  rw [Fintype.sum_sum_type,sl3TraceTotal hp.1] at t
  change sl3PrimeWeight G p + sl3PrimeWeight G q ≤ (Nat.card G : ℝ) at t
  have pos : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  linarith only [pos,t,sl3PrimeWeightLower hp bp dp,sl3PrimeWeightLower hp bq dq]

-- 定理41のうち分類に必要な場合。5以上の異なる素数の積が位数を割れば、その積を位数とする元がある。
theorem sl3PrimeProduct [Finite G] {q : ℕ} [Fact q.Prime] (hp : sl3Primitive G)
    (bp : 5 ≤ p) (bq : 5 ≤ q) (ne : p ≠ q) (d : p*q ∣ Nat.card G) :
    sl3HasOrder G (p*q) := by
  obtain ⟨x,a,b⟩ := sl3PrimeWeightOverlap hp bp bq ((dvd_mul_right _ _).trans d)
    ((dvd_mul_left _ _).trans d)
  have t := ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr ne).mul_dvd_of_dvd_of_dvd a b
  let y := x^(orderOf x / (p*q))
  exact ⟨y.val,y.property,(orderOf_injective G.subtype G.subtype_injective y).trans
    (orderOf_pow_orderOf_div (orderOf_pos x).ne' t)⟩

-- 35 が有限原始群の位数を割れば、位数35の元がある。
theorem sl3Theorem41ThirtyFive [Finite G] (hp : sl3Primitive G) (d : 35 ∣ Nat.card G) :
    sl3HasOrder G 35 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact sl3PrimeProduct (p:=5) (q:=7) hp (by decide) (by decide) (by decide) d
end
