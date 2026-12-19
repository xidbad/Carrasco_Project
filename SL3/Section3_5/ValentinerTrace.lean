import SL3.Section3_4.CyclotomicTrace
import SL3.Section3_5.ValentinerTwo
import SL3.Section3_5.CentralBounds

/-! §3.5.3　位数1080と互いに素な7乗に対応する自己同型で
トレースの候補を制限する。 -/
open Matrix Subgroup SL3Cyclo
noncomputable section
namespace SL3Val

def seventh (a b : ℂ) := a^7 - 7*a^5*b + 7*a^4 + 14*a^3*b^2 -
  21*a^2*b - 7*a*b^3 + 7*a + 7*b^2

theorem seventh_eq {H : Subgroup SL3C} [Finite H] (g : H) :
    sl3Tr (g.val^7) = seventh (sl3Tr g.val) (sl3Tr g.val⁻¹) := by
  have recu (n : ℕ) : sl3Tr (g.val^(n+3)) - sl3Tr g.val * sl3Tr (g.val^(n+2)) +
      sl3Tr g.val⁻¹ * sl3Tr (g.val^(n+1)) - sl3Tr (g.val^n) = 0 := by
    have e := SL3Reduction.recurrence g (g^n)
    rw [← pow_add,← pow_add,← pow_succ',add_comm 3,add_comm 2] at e
    exact congrArg Subtype.val e
  have r (n : ℕ) : sl3Tr (g.val^(n+3)) =
      sl3Tr g.val * sl3Tr (g.val^(n+2)) - sl3Tr g.val⁻¹ * sl3Tr (g.val^(n+1)) +
      sl3Tr (g.val^n) := by linear_combination recu n
  have r4 := r 4
  have r3 := r 3
  have r2 := r 2
  have r1 := r 1
  norm_num only [Nat.reduceAdd,pow_one] at r4 r3 r2 r1
  rw [r4,r3,r2,r1,sl3TrCube,sl3TrSquare,seventh]
  ring

theorem pair {H : Subgroup SL3C} (card : Nat.card H = 1080)
    {g h : SL3C} (hg : g ∈ H) (hh : h ∈ H) {s : ℤ}
    (e : sl3Tr g + sl3Tr h = (s : ℂ)) :
    seventh (sl3Tr g) (sl3Tr g⁻¹) + seventh (sl3Tr h) (sl3Tr h⁻¹) = (s : ℂ) := by
  have := sl3FiniteCard card (by decide)
  obtain ⟨σ,t⟩ := automorphism 1080 7 (by decide) (by decide)
  let x : H := ⟨g,hg⟩
  let y : H := ⟨h,hh⟩
  have pow (w : H) : w^1080 = 1 := by rw [← card]; exact pow_card_eq_one'
  have a : T x + T y = (s : A) := Subtype.ext (by
    change sl3Tr g + sl3Tr h = A.val (s : A)
    rw [map_intCast,e])
  have b := congrArg σ a
  rw [map_add,act (by decide) t x (pow x),act (by decide) t y (pow y),map_intCast] at b
  have c := congrArg A.val b
  rw [map_add,map_intCast] at c
  change sl3Tr (x.val^7) + sl3Tr (y.val^7) = _ at c
  rw [seventh_eq x,seventh_eq y] at c
  exact c

theorem realRoots {t : ℂ} (h : seventh t t + seventh (1-t) (1-t) = 1) :
    (2*t-1)^2 = 1 ∨ (2*t-1)^2 = 5 ∨ (2*t-1)^2 = 9 := by
  have e : ((2*t-1)^2-1)*(((2*t-1)^2-5)*((2*t-1)^2-9)) = 0 := by
    unfold seventh at h
    linear_combination -64/7*h
  simpa only [mul_eq_zero,sub_eq_zero] using e

theorem imagRoots {t : ℂ} (h : seventh t (-1-t) + seventh (-1-t) t = -1) :
    (2*t+1)^2 = -3 ∨ ((2*t+1)^2)^2 + 10*(2*t+1)^2 + 5 = 0 := by
  have e : ((2*t+1)^2 - -3)*(((2*t+1)^2)^2 + 10*(2*t+1)^2 + 5) = 0 := by
    unfold seventh at h
    linear_combination 64/7*h
  exact (mul_eq_zero.mp e).imp_left sub_eq_zero.mp

end SL3Val
end
