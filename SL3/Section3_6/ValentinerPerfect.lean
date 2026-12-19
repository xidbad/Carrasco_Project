import SL3.Section3_5.ValentinerSylow
import SL3.Section3_5.ProjectiveModels
import SL3.Section3_6.CentralNormalizers

/-! §3.5.3 と §3.6 の接続。L の完全性と指数10の部分群。 -/
open Subgroup
noncomputable section

theorem sl3LPerfect : Group.IsPerfect sl3L := by
  let D := ⁅sl3L,sl3L⁆
  have h : sl3H ≤ D := sl3JDerived.ge.trans (commutator_mono sl3J_le_L sl3J_le_L)
  have a := h (show sl3H1 ∈ sl3H from subset_closure (by simp))
  have w : sl3W ∈ sl3L := by
    have le : Subgroup.closure ({sl3W} : Set SL3C) ≤ sl3L := le_sup_right
    exact le (subset_closure (by simp))
  have n : sl3L ≤ normalizer (D : Set SL3C) := le_normalizer.trans (sl3NormalizerDerived _)
  have m := (mem_normalizer_iff.mp (n w) _).mp (D.pow_mem a 1)
  rw [show sl3W⁻¹ = sl3W from inv_eq_of_mul_eq_one_right (by rw [← sq,sl3W2]),
    sl3Wswap1] at m
  have wd : sl3W ∈ D := (D.mul_mem_cancel_right (D.pow_mem a 4)).mp
    ((D.mul_mem_cancel_left (D.pow_mem a 4)).mp m)
  have eq : D = sl3L := le_antisymm (commutator_le_self _)
    (sup_le h ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr wd)))
  refine ⟨?_⟩
  apply Subgroup.map_injective sl3L.subtype_injective
  rw [map_subtype_commutator,Subgroup.map_top,Subgroup.range_subtype]
  exact eq

theorem sl3LEmbedsE : ∃ A : SL3C, sl3E ≤ sl3Conjugate sl3L A := by
  have := sl3FiniteCard sl3L_card (by decide)
  have := sl3LPerfect
  have := sl3LQuotient_simple
  have z : sl3Center ≤ sl3L := (show sl3Center ≤ sl3J from le_sup_right).trans sl3J_le_L
  apply sl3ValentinerSylow z
  have c := sl3CentralOrder sl3L z
  rw [sl3L_card] at c
  change 1080 = 3 * Nat.card (sl3L ⧸ sl3Scalars sl3L) at c
  omega

-- L の中心を含む真の部分群の指数は少なくとも6である。
theorem sl3LLarge {H : Subgroup SL3C} (le : H ≤ sl3L) (z : sl3Center ≤ H)
    (d : 108 ∣ Nat.card H) (b : 108 < Nat.card H) : H = sl3L := by
  have := sl3FiniteCard sl3L_card (by decide)
  have := sl3LQuotient_simple
  let K := H.subgroupOf sl3L
  let q := QuotientGroup.mk' (sl3Scalars sl3L)
  have k : q.ker ≤ K := by
    unfold q
    rw [QuotientGroup.ker_mk']
    exact fun _ hx => z hx
  have i := K.index_mul_card
  rw [sl3L_card,show Nat.card K = Nat.card H from
    Nat.card_congr (subgroupOfEquivOfLe le).toEquiv] at i
  obtain ⟨a,ha⟩ := d
  have hi : K.index ≤ 5 := by
    have t := Nat.mul_le_mul_left K.index (show 216 ≤ Nat.card H by omega)
    omega
  by_contra ne
  have nt : K.map q ≠ ⊤ := by
    intro h
    have e := comap_map_eq_self k
    rw [h,comap_top] at e
    exact ne (le_antisymm le (subgroupOf_eq_top.mp e.symm))
  have m := sl3IndexBound _ nt
  have u := sl3CentralOrder sl3L (z.trans le)
  rw [sl3L_card] at u
  change 1080 = 3 * Nat.card (sl3L ⧸ sl3Scalars sl3L) at u
  have j := Nat.le_of_dvd (show 0 < K.index by
    by_contra! h
    rw [show K.index = 0 by omega,zero_mul] at i
    contradiction) (K.index_map_dvd (QuotientGroup.mk'_surjective (sl3Scalars sl3L)))
  have bad := m.trans (Nat.factorial_le (j.trans hi))
  exact (by decide : ¬ 360 ≤ Nat.factorial 5) (by
    rw [show Nat.card (sl3L ⧸ sl3Scalars sl3L) = 360 by omega] at bad
    exact bad)

-- E に加えてその外の元を一つ共有すれば、両方の群が一致する。
theorem sl3ValentinerMatch {G : Subgroup SL3C} (c : Nat.card G = 1080)
    {P Q : SL3C} (a : sl3E ≤ sl3Conjugate G P) (b : sl3E ≤ sl3Conjugate sl3L Q)
    (m : ∃ x ∈ sl3Conjugate G P, x ∈ sl3Conjugate sl3L Q ∧ x ∉ sl3E) :
    sl3UpToBasis G (fun K => K = sl3L) := by
  let D := sl3Conjugate G P ⊓ sl3Conjugate sl3L Q
  have le : sl3E ≤ D := le_inf a b
  have lt : sl3E < D := by
    obtain ⟨x,hx,hy,n⟩ := m
    exact lt_of_le_not_ge le (fun e => n (e ⟨hx,hy⟩))
  let H := sl3Conjugate D Q⁻¹
  have hin : H ≤ sl3L := by
    have u : H ≤ sl3Conjugate (sl3Conjugate sl3L Q) Q⁻¹ := map_mono inf_le_right
    rwa [sl3Conjugate_cancel] at u
  have hz : sl3Center ≤ H := by
    have z : sl3Center ≤ sl3C' := by rw [sl3CenterGen]; exact zpowers_le.mpr sl3Z_mem_C
    intro x hx
    refine ⟨x,le (sl3HessianChain.2.1 (sl3HessianChain.1 (z hx))),?_⟩
    change Q⁻¹*x*(Q⁻¹)⁻¹ = x
    rw [mem_center_iff.mp hx,mul_assoc,mul_inv_cancel,mul_one]
  have ch : Nat.card H = Nat.card D := card_map_of_injective (MulAut.conj Q⁻¹).injective
  have fin (R : SL3C) : Finite (sl3Conjugate G R) := sl3FiniteCard
    ((card_map_of_injective (MulAut.conj R).injective).trans c) (by decide)
  have := fin P
  have := fin (Q⁻¹*P)
  have : Finite D := Finite.of_injective (Subgroup.inclusion (show D ≤ sl3Conjugate G P from inf_le_left))
    (Subgroup.inclusion_injective _)
  have eq := sl3LLarge hin hz (by rw [ch,← sl3E_card]; exact card_dvd_of_le le)
    (by rw [ch,← sl3E_card]; exact card_lt_of_lt lt)
  have u : H ≤ sl3Conjugate (sl3Conjugate G P) Q⁻¹ := map_mono inf_le_left
  rw [eq,sl3Conjugate_mul] at u
  refine ⟨Q⁻¹*P,(Subgroup.eq_of_le_of_card_ge u ?_).symm⟩
  rw [sl3L_card]
  exact (show Nat.card (sl3Conjugate G (Q⁻¹*P)) = Nat.card G from
    card_map_of_injective (MulAut.conj _).injective).le.trans c.le
