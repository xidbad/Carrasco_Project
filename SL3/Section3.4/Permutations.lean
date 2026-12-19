import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import SL3.Common.Triple
import SL3.«Section3.4».SimpleOrders

/-! §§3.4.1–2. p.48 の A₅ と p.49 の7文字の置換群への同型。
添字は0から数える。置換の積は右から作用するので (142)(356) の逆を使う。 -/
open Subgroup Equiv
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def sl3Hx : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4
def sl3Hy : Perm (Fin 5) := swap 0 3 * swap 1 2
def sl3Hz : Perm (Fin 5) := swap 0 1 * swap 2 3

def sl3Ix : Perm (Fin 7) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5 * swap 5 6
def sl3Iy : Perm (Fin 7) := (swap 0 3 * swap 3 1 * swap 2 4 * swap 4 5)⁻¹
def sl3Iz : Perm (Fin 7) := swap 0 1 * swap 2 4

theorem sl3HSize {Γ : Type} [Group Γ] {x y z : Γ}
    (e0 : x^5 = 1)
    (e1 : y^2 = 1)
    (e2 : z^2 = 1)
    (e3 : y*x = x^4*y)
    (e4 : x*y = y*x^4)
    (e5 : z*y = y^1*z)
    (e6 : z*x^1*z = x^4*(z*x^4))
    (e7 : z*x^2*z = x^2*y^1*(z*x^2))
    (e8 : z*x^3*z = x^3*y^1*(z*x^3))
    (e9 : z*x^4*z = x^1*(z*x^1))
    (ne : y*x ≠ x*y) (out : z ∉ sl3Pair x y) : Nat.card (sl3Triple x y z) = 60 := by
  have s : x ∈ sl3Pair x y := subset_closure (by simp)
  have t : y ∈ sl3Pair x y := subset_closure (by simp)
  apply sl3TripleCard e0 e1 e2 e3 e4 e5 ne out
  intro i hi pos
  interval_cases i
  · exact ⟨_,(sl3Pair x y).pow_mem s 4,4,by decide,e6⟩
  · exact ⟨_,(sl3Pair x y).mul_mem ((sl3Pair x y).pow_mem s 2) ((sl3Pair x y).pow_mem t 1),2,by decide,e7⟩
  · exact ⟨_,(sl3Pair x y).mul_mem ((sl3Pair x y).pow_mem s 3) ((sl3Pair x y).pow_mem t 1),3,by decide,e8⟩
  · exact ⟨_,(sl3Pair x y).pow_mem s 1,1,by decide,e9⟩

def sl3HPerm := sl3Triple sl3Hx sl3Hy sl3Hz

theorem sl3HPerm_card : Nat.card sl3HPerm = 60 := by
  have ne : sl3Hy*sl3Hx ≠ sl3Hx*sl3Hy := by decide
  have out : sl3Hz ∉ sl3Pair sl3Hx sl3Hy :=
    sl3OutsidePair (p := 5) (q := 2) (a := 4) (by decide) (by decide) (by decide) ne (by decide)
  exact sl3HSize (x := sl3Hx) (y := sl3Hy) (z := sl3Hz)
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ne out

theorem sl3HGraph_card : Nat.card (sl3Triple (sl3H1,sl3Hx) (sl3MinusSwap,sl3Hy) (sl3H3,sl3Hz)) = 60 := by
  refine sl3HSize ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (sl3OutsideProd _ _ _ sl3Houtside)
  · exact Prod.ext sl3H5 (by decide)
  · exact Prod.ext sl3RelQ2 (by decide)
  · exact Prod.ext sl3B2 (by decide)
  · exact Prod.ext sl3Hflip (by decide)
  · exact Prod.ext sl3Hreverse (by decide)
  · exact Prod.ext (show sl3H3 * sl3MinusSwap = sl3MinusSwap^1 * sl3H3 by rw [pow_one,sl3BQ]) (by decide)
  · exact Prod.ext sl3Hswap1 (by decide)
  · exact Prod.ext sl3Hswap2 (by decide)
  · exact Prod.ext sl3Hswap3 (by decide)
  · exact Prod.ext sl3Hswap4 (by decide)
  · exact fun e => (by decide : sl3Hy*sl3Hx ≠ sl3Hx*sl3Hy) (congrArg Prod.snd e)

def sl3HPermEquiv : sl3H ≃* sl3HPerm :=
  sl3TripleEquiv sl3H1 sl3MinusSwap sl3H3 sl3Hx sl3Hy sl3Hz (by decide : 0 < 60)
    sl3H_card sl3HPerm_card sl3HGraph_card

theorem sl3ISize {Γ : Type} [Group Γ] {x y z : Γ}
    (e0 : x^7 = 1)
    (e1 : y^3 = 1)
    (e2 : z^2 = 1)
    (e3 : y*x = x^2*y)
    (e4 : x*y = y*x^4)
    (e5 : z*y = y^2*z)
    (e6 : z*x^1*z = x^3*y^2*(z*x^3))
    (e7 : z*x^2*z = x^5*(z*x^5))
    (e8 : z*x^3*z = x^1*y^1*(z*x^1))
    (e9 : z*x^4*z = x^6*y^1*(z*x^6))
    (e10 : z*x^5*z = x^2*(z*x^2))
    (e11 : z*x^6*z = x^4*y^2*(z*x^4))
    (ne : y*x ≠ x*y) (out : z ∉ sl3Pair x y) : Nat.card (sl3Triple x y z) = 168 := by
  have s : x ∈ sl3Pair x y := subset_closure (by simp)
  have t : y ∈ sl3Pair x y := subset_closure (by simp)
  apply sl3TripleCard e0 e1 e2 e3 e4 e5 ne out
  intro i hi pos
  interval_cases i
  · exact ⟨_,(sl3Pair x y).mul_mem ((sl3Pair x y).pow_mem s 3) ((sl3Pair x y).pow_mem t 2),3,by decide,e6⟩
  · exact ⟨_,(sl3Pair x y).pow_mem s 5,5,by decide,e7⟩
  · exact ⟨_,(sl3Pair x y).mul_mem ((sl3Pair x y).pow_mem s 1) ((sl3Pair x y).pow_mem t 1),1,by decide,e8⟩
  · exact ⟨_,(sl3Pair x y).mul_mem ((sl3Pair x y).pow_mem s 6) ((sl3Pair x y).pow_mem t 1),6,by decide,e9⟩
  · exact ⟨_,(sl3Pair x y).pow_mem s 2,2,by decide,e10⟩
  · exact ⟨_,(sl3Pair x y).mul_mem ((sl3Pair x y).pow_mem s 4) ((sl3Pair x y).pow_mem t 2),4,by decide,e11⟩

def sl3IPerm := sl3Triple sl3Ix sl3Iy sl3Iz

theorem sl3IPerm_card : Nat.card sl3IPerm = 168 := by
  have ne : sl3Iy*sl3Ix ≠ sl3Ix*sl3Iy := by decide
  have out : sl3Iz ∉ sl3Pair sl3Ix sl3Iy :=
    sl3OutsidePair (p := 7) (q := 3) (a := 2) (by decide) (by decide) (by decide) ne (by decide)
  exact sl3ISize (x := sl3Ix) (y := sl3Iy) (z := sl3Iz)
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ne out

theorem sl3IGraph_card : Nat.card (sl3Triple (sl3I1,sl3Ix) (sl3T,sl3Iy) (sl3I2,sl3Iz)) = 168 := by
  refine sl3ISize ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (sl3OutsideProd _ _ _ sl3Ioutside)
  · exact Prod.ext sl3I7 (by decide)
  · exact Prod.ext sl3RelT3 (by decide)
  · exact Prod.ext sl3C2 (by decide)
  · exact Prod.ext sl3Iflip (by decide)
  · exact Prod.ext sl3Ireverse (by decide)
  · exact Prod.ext sl3CT (by decide)
  · exact Prod.ext sl3Iswap1 (by decide)
  · exact Prod.ext sl3Iswap2 (by decide)
  · exact Prod.ext sl3Iswap3 (by decide)
  · exact Prod.ext sl3Iswap4 (by decide)
  · exact Prod.ext sl3Iswap5 (by decide)
  · exact Prod.ext sl3Iswap6 (by decide)
  · exact fun e => (by decide : sl3Iy*sl3Ix ≠ sl3Ix*sl3Iy) (congrArg Prod.snd e)

def sl3IPermEquiv : sl3I ≃* sl3IPerm :=
  sl3TripleEquiv sl3I1 sl3T sl3I2 sl3Ix sl3Iy sl3Iz (by decide : 0 < 168)
    sl3I_card sl3IPerm_card sl3IGraph_card

theorem sl3HPerm_eq : sl3HPerm = alternatingGroup (Fin 5) := by
  apply Subgroup.eq_of_le_of_card_ge
  · apply (Subgroup.closure_le _).mpr
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe,
      Equiv.Perm.mem_alternatingGroup]
    simp [sl3Hx,sl3Hy,sl3Hz]
  · rw [sl3HPerm_card,nat_card_alternatingGroup]
    simp; decide

def sl3HEquivA5 : sl3H ≃* alternatingGroup (Fin 5) :=
  sl3HPermEquiv.trans (MulEquiv.subgroupCongr sl3HPerm_eq)

theorem sl3H_simple : IsSimpleGroup sl3H := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  exact sl3HEquivA5.isSimpleGroup

end
