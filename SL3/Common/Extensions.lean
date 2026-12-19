import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import SL3.Common.Basic

/-! §§3.3, 3.5. 正規部分群に生成元を一つ加えたときの指数。 -/
open Subgroup
noncomputable section
-- 自然数としての位数が正なら部分群は有限である。
theorem sl3FiniteCard {Γ : Type} [Group Γ] {H : Subgroup Γ} {n : ℕ} (h : Nat.card H = n) (hn : 0 < n) :
    Finite H := (Nat.card_pos_iff.mp (h.symm ▸ hn : 0 < Nat.card H)).2

variable {Γ : Type} [Group Γ]
-- 指数 p の拡大で使う位数、各元の p 乗の所属、剰余類表示の三条件をまとめる。
def sl3Step (K G : Subgroup Γ) (x : Γ) (p : ℕ) :=
  Nat.card G = p * Nat.card K ∧ (∀ g ∈ G, g^p ∈ K) ∧
  ∀ g ∈ G, ∃ i < p, ∃ k ∈ K, g = k*x^i


-- K を正規化する群外の元 x の p 乗が K に入るとき、素数 p に対する拡大の位数と剰余類を求める。
theorem sl3Extension {K G : Subgroup Γ} {x : Γ} {p : ℕ} [Fact p.Prime]
    (h : G = K ⊔ zpowers x) (hn : x ∈ normalizer (K : Set Γ))
    (hp : x^p ∈ K) (hx : x ∉ K) :
    Nat.card G = p * Nat.card K ∧
    (∀ g ∈ G, g^p ∈ K) ∧
    ∀ g ∈ G, ∃ i < p, ∃ k ∈ K, g = k*x^i := by
  classical
  have le : K ≤ G := h.symm ▸ le_sup_left
  have xm : x ∈ G := by rw [h]; exact zpowers_le.mp le_sup_right
  let t : G := ⟨x,xm⟩
  let N := K.subgroupOf G
  have : N.Normal := (normal_subgroupOf_iff_le_normalizer le).mpr
    (by rw [h]; exact sup_le le_normalizer (zpowers_le.mpr hn))
  let q := QuotientGroup.mk' N
  have ord : orderOf (q t) = p := orderOf_eq_prime
    (by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hp)
    (fun e => hx ((QuotientGroup.eq_one_iff t).mp e))
  have gen : N ⊔ zpowers t = ⊤ := by
    apply Subgroup.map_injective G.subtype_injective
    rw [Subgroup.map_sup,map_subgroupOf_eq_of_le le,MonoidHom.map_zpowers,Subgroup.map_top,range_subtype]
    exact h.symm
  have allq : zpowers (q t) = ⊤ := by
    have e := congrArg (Subgroup.map q) gen
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,Subgroup.map_top,
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)] at e
    have b : N.map q = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨g,hg,rfl⟩
      exact (QuotientGroup.eq_one_iff g).mpr hg
    rwa [b,bot_sup_eq] at e
  constructor
  · have c := Nat.card_zpowers (q t)
    rw [allq,card_top,ord] at c
    rw [card_eq_card_quotient_mul_card_subgroup N,c]
    exact congrArg (p * ·) (Nat.card_congr (subgroupOfEquivOfLe le).toEquiv)
  constructor
  · intro g hg
    let u : G := ⟨g,hg⟩
    have m : q u ∈ zpowers (q t) := by rw [allq]; trivial
    have d := orderOf_dvd_of_mem_zpowers m
    rw [ord] at d
    exact (QuotientGroup.eq_one_iff (u^p)).mp (show q (u^p) = 1 by
      rw [map_pow]; exact orderOf_dvd_iff_pow_eq_one.mp d)
  intro g hg
  let u : G := ⟨g,hg⟩
  have m : q u ∈ zpowers (q t) := by rw [allq]; trivial
  have fin : IsOfFinOrder (q t) := orderOf_pos_iff.mp (by rw [ord]; exact (Fact.out : p.Prime).pos)
  rw [fin.mem_zpowers_iff_mem_range_orderOf,ord,Finset.mem_image] at m
  obtain ⟨i,hi,eq⟩ := m
  have k : u * (t^i)⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp (show q _ = 1 by
    rw [map_mul,map_inv,map_pow,eq,mul_inv_cancel])
  exact ⟨i,Finset.mem_range.mp hi,g*(x^i)⁻¹,k,by simp⟩

-- 生成元の共役に関する条件から生成部分群の正規化を導く。
theorem sl3NormalizesClosure {X : Set Γ} {x : Γ} [Finite (closure X)]
    (h : ∀ y ∈ X, x*y*x⁻¹ ∈ closure X) : x ∈ normalizer (closure X : Set Γ) := by
  rw [mem_normalizer_iff_map_conj_eq]
  apply Subgroup.eq_of_le_of_card_ge
  · exact Subgroup.map_le_iff_le_comap.mpr ((closure_le _).mpr h)
  · rw [Subgroup.card_map_of_injective (MulAut.conj x).injective]

end
