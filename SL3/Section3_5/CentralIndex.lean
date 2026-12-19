import Mathlib.GroupTheory.Transfer
import SL3.Common.PerfectReduction
import SL3.Section3_3.HessianRelations

/-! §3.5 の補足。位数3の中心を含む完全群の Sylow 3 部分群は非可換。
本文の位数の候補から分裂拡大 (J), (K) を除くための補題。 -/
open Subgroup
noncomputable section

-- 中心を含む有限完全群では可換部分群の指数が 3 の倍数になる。
theorem sl3TransferIndex {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]
    (z : sl3Center ≤ G) (H : Subgroup G) [IsMulCommutative H] : 3 ∣ H.index := by
  let : CommGroup H := { (inferInstance : Group H) with mul_comm := mul_comm' }
  let a : G := ⟨sl3Z,z sl3Z_center⟩
  have key (k : ℕ) (b : G) (_ : b⁻¹*a^k*b ∈ H) : b⁻¹*a^k*b = a^k := by
    have c : Commute b⁻¹ a := Subtype.ext (mem_center_iff.mp sl3Z_center _)
    rw [(c.pow_right k).eq,mul_assoc,inv_mul_cancel,mul_one]
  let f := MonoidHom.id H
  have t : f.transfer a = 1 :=
    Group.Abelianization.commutator_le_ker f.transfer Group.IsPerfect.mem_commutator
  rw [MonoidHom.transfer_eq_pow f a key] at t
  have u : a^H.index = 1 := congrArg Subtype.val t
  have d := orderOf_dvd_of_pow_eq_one u
  have ord : orderOf a = 3 := orderOf_eq_prime (Subtype.ext sl3RelZ3)
    (fun e => sl3Z_ne (congrArg Subtype.val e))
  rwa [ord] at d

-- 中心を含む有限完全群をスカラー部分群で割った商群の位数は 9 の倍数である。
theorem sl3PerfectCenterOrder {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]
    (z : sl3Center ≤ G) : 9 ∣ Nat.card (G ⧸ sl3Scalars G) := by
  have : IsMulCommutative (sl3Scalars G) := IsMulCommutative.of_comm
    (fun a b => Subtype.ext (Subtype.ext (mem_center_iff.mp
      (show b.val.val ∈ sl3Center from b.property) a.val.val)))
  have d := sl3TransferIndex z (sl3Scalars G)
  have n : Nat.card (sl3Scalars G) = 3 :=
    (Nat.card_congr (subgroupOfEquivOfLe z).toEquiv).trans sl3Center_card
  have card := (sl3Scalars G).index_mul_card
  rw [n] at card
  have nine : 3^2 ∣ Nat.card G := by
    rw [← card,sq]; exact Nat.mul_dvd_mul d dvd_rfl
  obtain ⟨H,hH,_⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_three
    (⊤ : Subgroup G) (by rw [Subgroup.card_top]; exact nine : 3^2 ∣ Nat.card (⊤ : Subgroup G))
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hH
  have idx := sl3TransferIndex z H
  have u := H.index_mul_card
  rw [hH,sl3CentralOrder G z] at u
  obtain ⟨i,hi⟩ := idx
  rw [hi] at u
  change 3*i*9 = 3*Nat.card (G ⧸ sl3Scalars G) at u
  exact ⟨i,by omega⟩

end
