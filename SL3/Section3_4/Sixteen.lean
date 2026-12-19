import Mathlib.GroupTheory.Nilpotent
import SL3.Section3_4.Multipliers

/-! 定理42 (p.47) の 2 群の場合。まず位数16の群の中で可換な指数2の部分群を選ぶ。 -/
open Subgroup
noncomputable section

theorem sl3CentralPair {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}
    (c : Nat.card Γ = 2^n) (pos : 0 < n) :
    ∃ Z : Subgroup Γ, Nat.card Z = 2 ∧ Z ≤ center Γ := by
  obtain ⟨k,hk,e⟩ := IsPGroup.card_center_eq_prime_pow c pos
  exact Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two (center Γ)
    (show 2^1 ∣ Nat.card (center Γ) by rw [e]; exact pow_dvd_pow _ hk)

theorem sl3AbelianEight {Γ : Type} [Group Γ] [Finite Γ] (c : Nat.card Γ = 16) :
    ∃ B : Subgroup Γ, Nat.card B = 8 ∧ IsMulCommutative B := by
  obtain ⟨Z,cz,z⟩ := sl3CentralPair (n:=4) c (by decide)
  have := normal_of_le_center z
  let q := QuotientGroup.mk' Z
  have cq : Nat.card (Γ ⧸ Z) = 8 := by
    have t := Z.index_mul_card
    rw [index_eq_card,cz,c] at t
    omega
  obtain ⟨Y,cy,y⟩ := sl3CentralPair (n:=3) cq (by decide)
  obtain ⟨v,o⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card Y by rw [cy])
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective Z v.val
  change q x = v.val at hx
  have oe := (orderOf_injective Y.subtype Y.subtype_injective v).trans o
  have gen : zpowers (q x) = Y := by
    rw [hx]
    exact eq_of_le_of_card_ge (zpowers_le.mpr v.property) (by rw [Nat.card_zpowers,cy]; exact oe.ge)
  let A := Y.comap q
  have ca : Nat.card A = 4 := by
    have h := A.index_mul_card
    have u := Y.index_mul_card
    rw [cy,cq] at u
    rw [show A.index = Y.index from index_comap_of_surjective _ (QuotientGroup.mk'_surjective Z),c] at h
    rw [show Y.index = 4 by omega] at h
    omega
  let C := centralizer ({x} : Set Γ)
  have ic : C.index ≤ 2 := by
    rw [show C.index = (conjugatesOf x).ncard from index_centralizer_eq_ncard x,← cz]
    change _ ≤ Nat.card (Z : Set Γ)
    rw [
      Nat.card_coe_set_eq]
    apply Set.ncard_le_ncard_of_injOn (fun b => b*x⁻¹) _ (mul_left_injective _).injOn
    intro b hb
    obtain ⟨g,rfl⟩ := isConj_iff.mp hb
    change _ ∈ Z
    rw [← QuotientGroup.eq_one_iff]
    change q _ = 1
    have m := mem_center_iff.mp (y v.property) (q g)
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,hx,m,mul_inv_cancel_right,mul_inv_cancel]
  have cc : 8 ∣ Nat.card C := by
    have h := C.index_mul_card
    rw [c] at h
    interval_cases C.index <;> omega
  have ac : A ≤ C := by
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=2) ca
    have ax : x ∈ A := show q x ∈ Y from hx.symm ▸ v.property
    exact fun g hg => mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (mul_comm' (⟨g,hg⟩ : A) ⟨x,ax⟩))
  obtain ⟨B,cb,ab,bc⟩ := Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_two
    (show Nat.card A ∣ 2^3 by rw [ca]; decide) cc ac
  have az : A.subgroupOf B ≤ center B := by
    intro a ha
    change q a.val ∈ Y at ha
    rw [← gen] at ha
    obtain ⟨i,hi⟩ := ha
    change q x ^ i = q a.val at hi
    have e : a.val*(x^i)⁻¹ ∈ Z := by
      rw [← QuotientGroup.eq_one_iff]
      change q _ = 1
      rw [map_mul,map_inv,map_zpow,hi,mul_inv_cancel]
    apply mem_center_iff.mpr
    intro b
    have w : Commute x b.val := (mem_centralizer_singleton_iff.mp (bc b.property)).symm
    have r : Commute b.val (a.val*(x^i)⁻¹) := mem_center_iff.mp (z e) _
    exact Subtype.ext (by simpa using (r.mul_right (w.symm.zpow_right i)).eq)
  have := normal_of_le_center az
  have ci : Nat.card (B ⧸ A.subgroupOf B) = 2 := by
    have i := (A.subgroupOf B).index_mul_card
    rw [index_eq_card,Nat.card_congr (subgroupOfEquivOfLe ab).toEquiv,ca,cb] at i
    omega
  have := isCyclic_of_prime_card ci
  exact ⟨B,cb,(QuotientGroup.mk' (A.subgroupOf B)).isMulCommutative_of_isCyclic_of_ker_le_center
    (by rw [QuotientGroup.ker_mk']; exact az)⟩

end
