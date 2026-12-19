import SL3.Section34.Simple
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card

/-! §§3.5–3.6 pp.49–52. スカラー部分群と中心拡大。 -/
open Matrix
noncomputable section

def sl3Center := Subgroup.center SL3C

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

theorem sl3CentralOrder (G : Subgroup SL3C) (h : sl3Center ≤ G) :
    Nat.card G = 3 * Nat.card (G ⧸ sl3Center.subgroupOf G) := by
  have hc : Nat.card (sl3Center.subgroupOf G) = 3 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv).trans sl3Center_card
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (sl3Center.subgroupOf G),hc,mul_comm]

def sl3J := sl3H ⊔ sl3Center
def sl3K := sl3I ⊔ sl3Center

def sl3Lambda1 : ℂ := (-1 + Complex.I * (Real.sqrt 15 : ℂ))/4
def sl3Lambda2 : ℂ := (-1 - Complex.I * (Real.sqrt 15 : ℂ))/4
def sl3W := sl3Golden sl3Lambda1 sl3Lambda2 (by
  have hr : (Real.sqrt 15 : ℂ)^2 = 15 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)
  unfold sl3Lambda1 sl3Lambda2
  linear_combination -(Real.sqrt 15 : ℂ)^2 * Complex.I_sq / 16 + hr / 16)

/-- p.51 の A₅ は §3.4.1 の H を用いる。 -/
def sl3L := sl3H ⊔ Subgroup.closure ({sl3W} : Set SL3C)

end

