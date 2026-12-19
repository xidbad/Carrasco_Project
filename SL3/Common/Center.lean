import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import SL3.Common.RootsOfUnity

/-! §§3.3–3.6　SL(3, ℂ) の中心とスカラー行列。 -/
open Matrix
noncomputable section

-- SL(3, ℂ) の中心を部分群として定める。
def sl3Center := Subgroup.center SL3C

-- SL(3, ℂ) の中心の位数は 3 である。
theorem sl3Center_card : Nat.card sl3Center = 3 := by
  have e : sl3Center ≃* rootsOfUnity 3 ℂ :=
    SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin 3)
  exact (Nat.card_congr e.toEquiv).trans (Complex.card_rootsOfUnity 3)

/-- 例45. 中心の元はちょうど I, ωI, ω²I。 -/
theorem sl3Example45 (g : SL3C) : g ∈ sl3Center ↔
    ∃ i : ℕ, i < 3 ∧ scalar (Fin 3) (sl3Omega^i) = g.val := by
  rw [sl3Center,SpecialLinearGroup.mem_center_iff,Fintype.card_fin]
  constructor
  · rintro ⟨r,hr,e⟩
    have h : IsPrimitiveRoot sl3Omega 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    obtain ⟨i,hi,rfl⟩ := h.eq_pow_of_pow_eq_one hr
    exact ⟨i,hi,e⟩
  · rintro ⟨i,_,e⟩
    exact ⟨_, by rw [← pow_mul,mul_comm,pow_mul,sl3Omega_cube,one_pow],e⟩

-- 中心を含む群の位数は中心で割った商群の位数の3倍になる。
theorem sl3CentralOrder (G : Subgroup SL3C) (h : sl3Center ≤ G) :
    Nat.card G = 3 * Nat.card (G ⧸ sl3Center.subgroupOf G) := by
  have hc : Nat.card (sl3Center.subgroupOf G) = 3 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv).trans sl3Center_card
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (sl3Center.subgroupOf G),hc,mul_comm]

end
