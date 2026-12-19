import SL3.Section3_4.TraceReduction
import SL3.Section3_4.ScalarCube
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! 定理43。位数の指定した素数部分だけに作用する自己同型。 -/
open Matrix
noncomputable section
namespace SL3Cyclo
abbrev A := algebraicClosure ℚ ℂ
abbrev Aut := A ≃ₐ[ℚ] A

theorem automorphism (N k : ℕ) (pos : 0 < N) (co : k.Coprime N) :
    ∃ σ : Aut, ∀ z : A, z^N = 1 → σ z = z^k := by
  have : NeZero N := ⟨pos.ne'⟩
  have hz := Complex.isPrimitiveRoot_exp N pos.ne'
  let z : A := ⟨_,mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow pos
    (by rw [hz.pow_eq_one]; exact isAlgebraic_one))⟩
  have h : IsPrimitiveRoot z N := IsPrimitiveRoot.of_map_of_injective
    (f := A.val) hz A.val.injective
  have conj : IsConjRoot ℚ (z^k) z :=
    (Polynomial.cyclotomic_eq_minpoly_rat (h.pow_of_coprime k co) pos).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat h pos)
  obtain ⟨σ,e⟩ := conj.exists_algEquiv
  refine ⟨σ,?_⟩
  intro w hw
  obtain ⟨i,_,rfl⟩ := h.eq_pow_of_pow_eq_one hw
  rw [map_pow,e,pow_right_comm]

theorem choose (N p a b : ℕ) (pos : 0 < N) (pr : p.Prime) (co : b.Coprime p)
    (ha : 0 < a) :
    ∃ k : ℕ, k.Coprime N ∧ k ≡ b [MOD p^a] ∧
      ∀ d, d ∣ N → ¬ p ∣ d → k ≡ 1 [MOD d] := by
  obtain ⟨e,m,hm,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p pr.ne_one
  obtain ⟨k,u,v⟩ := Nat.chineseRemainder ((pr.coprime_iff_not_dvd.mpr hm).pow_left a) b 1
  have t : k.Coprime p := (u.of_dvd (dvd_pow_self p ha.ne')).gcd_eq.trans co
  refine ⟨k,by rw [h]; exact (t.pow_right e).mul_right (v.gcd_eq.trans (Nat.gcd_one_left _)),u,?_⟩
  intro d hd nd
  rw [h] at hd
  exact v.of_dvd ((pr.coprime_pow_of_not_dvd nd).dvd_of_dvd_mul_left hd)

variable {G : Subgroup SL3C} [Finite G]

def alg (z : ℂ) {n : ℕ} (pos : 0 < n) (e : z^n = 1) : A :=
  ⟨z,mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow pos (by rw [e]; exact isAlgebraic_one))⟩

def T (g : G) : A := ⟨sl3Tr g.val,mem_algebraicClosure_iff.mpr (by
  obtain ⟨P,a,e⟩ := SL3Reduction.spectrum g
  have m (i : Fin 3) : IsAlgebraic ℚ (a i : ℂ) :=
    (a i).property.isAlgebraic.extendScalars (by exact Int.cast_injective)
  rw [← sl3TrConj P,sl3Tr,e,trace_diagonal]
  simpa [Fin.sum_univ_succ] using (m 0).add ((m 1).add (m 2)))⟩

theorem act {N k : ℕ} (pos : 0 < N) {σ : Aut} (s : ∀ z : A, z^N = 1 → σ z = z^k)
    (x : G) (h : x^N = 1) : σ (T x) = T (x^k) := by
  obtain ⟨P,a,e⟩ := SL3Reduction.spectrum x
  let z (i : Fin 3) := alg (a i) pos (by
    simpa using congrArg (fun u : SL3Reduction.R => (u : ℂ)) (SL3Reduction.eigenPow e h i))
  have q (i : Fin 3) : z i ^ N = 1 := Subtype.ext (by
    simpa [z,alg] using congrArg (fun u : SL3Reduction.R => (u : ℂ)) (SL3Reduction.eigenPow e h i))
  have formula (j : ℕ) : T (x^j) = ∑ i, z i ^ j := by
    apply Subtype.ext
    change sl3Tr (x.val^j) = _
    rw [← sl3TrConj P,show P*x.val^j*P⁻¹ = (P*x.val*P⁻¹)^j by
      change MulAut.conj P (x.val^j) = _
      rw [map_pow]; rfl,sl3Tr,SpecialLinearGroup.coe_pow,e,diagonal_pow,trace_diagonal]
    simp [z,alg,Fin.sum_univ_succ]
  have u := formula 1
  rw [pow_one] at u
  simp only [pow_one] at u
  rw [u,formula,map_sum]
  exact Finset.sum_congr rfl (fun i _ => s _ (q i))

theorem moves {p : ℕ} (hp : p = 5 ∨ p = 7) (x : G) (o : orderOf x = p)
    (σ : Aut) (s : ∀ y : G, y^p = 1 → σ (T y) = T (y^3)) :
    σ (T x) ≠ T x := by
  intro h
  have q : x^p = 1 := by rw [← o,pow_orderOf_eq_one]
  have step (i : ℕ) (e : T (x^i) = T x) : T (x^(i*3)) = T x := by
    rw [pow_mul,← s _ (by rw [pow_right_comm,q,one_pow]),e,h]
  have a := (s x q).symm.trans h
  have b := step 3 a
  have c := step 9 b
  have neg : x^(p-1) = x⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p),q])
  have both : T (x^2) = T x ∧ T (x⁻¹) = T x := by
    rw [← neg]
    rcases hp with rfl|rfl
    · rw [pow_eq_pow_of_modEq (show 2 ≡ 9*3 [MOD 5] by decide) q,
        pow_eq_pow_of_modEq (show 5-1 ≡ 3*3 [MOD 5] by decide) q]
      exact ⟨c,b⟩
    · rw [pow_eq_pow_of_modEq (show 2 ≡ 3*3 [MOD 7] by decide) q,
        pow_eq_pow_of_modEq (show 7-1 ≡ 9*3 [MOD 7] by decide) q]
      exact ⟨b,c⟩
  have inv : sl3Tr x.val⁻¹ = sl3Tr x.val := congrArg Subtype.val both.2
  have sq : sl3Tr (x.val^2) = sl3Tr x.val := congrArg Subtype.val both.1
  have cu : sl3Tr (x.val^3) = sl3Tr x.val := congrArg Subtype.val a
  rw [sl3TrSquare,inv] at sq
  rw [sl3TrCube,inv] at cu
  apply sl3TrNeThree ((orderOf_injective G.subtype G.subtype_injective x).trans o) (by omega) inv
  change sl3Tr x.val = 3
  linear_combination (sl3Tr x.val)*sq - cu

theorem small {n k : ℕ} (h : ¬ 9 ∣ n) (f : ∀ d, d ∣ n → ¬ 3 ∣ d → k ≡ 1 [MOD d])
    (v : k ≡ 4 [MOD 9]) : k ≡ 1 [MOD n] := by
  by_cases t : 3 ∣ n
  · obtain ⟨m,rfl⟩ := t
    have u : ¬ 3 ∣ m := fun d => h (Nat.mul_dvd_mul_left 3 d)
    exact (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.prime_three.coprime_iff_not_dvd).mpr u)).mp
      ⟨(v.of_dvd (by decide : 3 ∣ 9)).trans (by decide), f m (dvd_mul_left _ _) u⟩
  exact f n dvd_rfl t

theorem separate {r x y z : A} (pr : IsPrimitiveRoot r 9) (τ : Aut)
    (t : τ r = r^4) (a : τ x = x) (b : τ y = y) (c : τ z = z)
    (eq : z + r*y + r^2*x = 0) : x = 0 := by
  have h := congrArg τ eq
  simp only [map_add,map_mul,map_pow,map_zero,a,b,c,t] at h
  have j := congrArg τ h
  simp only [map_add,map_mul,map_pow,map_zero,a,b,c,t] at j
  have cancel (u v : A) (ne : u ≠ v) (hu : z + u*y + u^2*x = 0)
      (hv : z + v*y + v^2*x = 0) : y + (u+v)*x = 0 :=
    (mul_eq_zero.mp (show (u-v)*(y+(u+v)*x) = 0 by linear_combination hu - hv)).resolve_left
      (sub_ne_zero.mpr ne)
  have md {a b : ℕ} (h : r^a = r^b) : a ≡ b [MOD 9] :=
    (pr.eq_orderOf.symm ▸ (IsOfFinOrder.pow_eq_pow_iff_modEq (pr.isOfFinOrder (by decide))).mp h)
  have n : r ≠ r^4 := fun e => (by decide : ¬ 1 ≡ 4 [MOD 9])
    (md ((pow_one r).trans e))
  have m : r ≠ (r^4)^4 := by
    rw [← pow_mul]
    exact fun e => (by decide : ¬ 1 ≡ 4*4 [MOD 9]) (md ((pow_one r).trans e))
  have l : r^4 ≠ (r^4)^4 := by
    rw [← pow_mul]
    exact fun e => (by decide : ¬ 4 ≡ 4*4 [MOD 9]) (md e)
  apply (mul_eq_zero.mp (show (r^4-(r^4)^4)*x = 0 by
    linear_combination cancel _ _ n eq h - cancel _ _ m eq j)).resolve_left (sub_ne_zero.mpr l)

theorem force {p : ℕ} (hp : p = 5 ∨ p = 7) (x y z : G) (o : orderOf x = p)
    (r : A) (pr : IsPrimitiveRoot r 9)
    (eq : T z + r*T y + r^2*T x = 0) : sl3HasOrder G (9*p) := by
  by_contra no
  let N := 9 * Nat.card G
  have pos : 0 < N := Nat.mul_pos (by decide) Nat.card_pos
  have nine : 9 ∣ N := dvd_mul_right _ _
  have dv (w : G) : orderOf w ∣ N := (orderOf_dvd_natCard w).trans (dvd_mul_left _ _)
  have dp : p ∣ N := o ▸ dv x
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  have cp : Nat.Coprime 9 p := by rcases hp with rfl|rfl <;> decide
  obtain ⟨k,ck,hk,fk⟩ := choose N p 1 3 pos pp (by rcases hp with rfl|rfl <;> decide) (by decide)
  rw [pow_one] at hk
  obtain ⟨l,cl,hl,fl⟩ := choose N 3 2 4 pos Nat.prime_three (by decide) (by decide)
  obtain ⟨σ,s⟩ := automorphism N k pos ck
  obtain ⟨τ,t⟩ := automorphism N l pos cl
  have rn : r^N = 1 := by obtain ⟨m,hm⟩ := nine; rw [hm,pow_mul,pr.pow_eq_one,one_pow]
  have sr : σ r = r := (s _ rn).trans ((pow_eq_pow_of_modEq
    (fk 9 nine (by rcases hp with rfl|rfl <;> decide)) pr.pow_eq_one).trans (pow_one r))
  have tr : τ r = r^4 := (t _ rn).trans (pow_eq_pow_of_modEq hl pr.pow_eq_one)
  have mov := moves hp x o σ (by
    intro w hw
    rw [act pos s w (orderOf_dvd_iff_pow_eq_one.mp (dv w)),pow_eq_pow_of_modEq hk hw])
  have fixed (w : G) : τ (σ (T w) - T w) = σ (T w) - T w := by
    rw [act pos s w (orderOf_dvd_iff_pow_eq_one.mp (dv w))]
    by_cases d : p ∣ orderOf w
    · have nd : ¬ 9 ∣ orderOf w := by
        intro b
        have v := cp.mul_dvd_of_dvd_of_dvd b d
        let a := w^(orderOf w / (9*p))
        exact no ⟨a.val,a.property,(orderOf_injective G.subtype G.subtype_injective a).trans
          (orderOf_pow_orderOf_div (orderOf_pos w).ne' v)⟩
      have u := small nd (fun i hi => fl i (hi.trans (dv w))) hl
      have v := (pow_eq_pow_of_modEq u (pow_orderOf_eq_one w)).trans (pow_one w)
      rw [map_sub,act pos t _ (orderOf_dvd_iff_pow_eq_one.mp (dv (w^k))),
        act pos t _ (orderOf_dvd_iff_pow_eq_one.mp (dv w)),pow_right_comm w k l,v]
    rw [pow_eq_pow_of_modEq (fk _ (dv w) d) (pow_orderOf_eq_one w),pow_one,sub_self,map_zero]
  have h := congrArg σ eq
  simp only [map_add,map_mul,map_pow,map_zero,sr] at h
  apply mov
  apply sub_eq_zero.mp
  apply separate pr τ tr (fixed x) (fixed y) (fixed z)
  linear_combination h - eq

theorem relation (g : SL3C) :
    sl3Tr (sl3U^2*g) + (sl3Epsilon*sl3Omega^2)*sl3Tr (sl3U*g) +
      (sl3Epsilon*sl3Omega^2)^2*sl3Tr g = 0 := by
  have w : sl3Omega^4 = sl3Omega := by rw [show 4 = 3+1 by decide,pow_succ,sl3Omega_cube,one_mul]
  simp only [sl3Tr,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_pow]
  simp [sl3U,sq,trace,Fin.sum_univ_succ,vecMul,dotProduct]
  linear_combination sl3Epsilon^2 * (g.val 0 0 + g.val 1 1 + g.val 2 2) * w +
    sl3Epsilon^2 * (g.val 0 0 + g.val 1 1 + g.val 2 2) * sl3Omega_sum +
    sl3Epsilon^2 * g.val 2 2 * sl3Omega_cube

end SL3Cyclo

open SL3Cyclo in
theorem sl3Theorem43 {G : Subgroup SL3C} [Finite G] (p : ℕ) (hp : p ∈ ({5,7} : Set ℕ))
    (u : sl3ContainsU G) (g : sl3HasOrder G p) : sl3HasOrder G (9*p) := by
  obtain ⟨P,v,hv,e⟩ := u
  obtain ⟨x,hx,o⟩ := g
  let a : G := ⟨x,hx⟩
  let b : G := ⟨v,hv⟩
  have prim : IsPrimitiveRoot (sl3Epsilon*sl3Omega^2) 9 := by
    rw [← sl3Epsilon_cube,← pow_succ',sl3Epsilon,← pow_mul]
    exact (Complex.isPrimitiveRoot_exp 9 (by decide)).pow_of_coprime _ (by decide)
  let r := alg _ (by decide : 0 < 9) prim.pow_eq_one
  have pr : IsPrimitiveRoot r 9 := IsPrimitiveRoot.of_map_of_injective (f := A.val) prim A.val.injective
  apply force (by simpa using hp : p = 5 ∨ p = 7) a (b*a) (b^2*a)
    ((orderOf_injective G.subtype G.subtype_injective a).symm.trans o) r pr
  apply Subtype.ext
  change sl3Tr (v^2*x) + (sl3Epsilon*sl3Omega^2)*sl3Tr (v*x) +
    (sl3Epsilon*sl3Omega^2)^2*sl3Tr x = 0
  have t (y : SL3C) : sl3Tr y = sl3Tr (MulAut.conj P y) := (sl3TrConj P y).symm
  change MulAut.conj P v = sl3U at e
  rw [t (v^2*x),t (v*x),t x,map_mul,map_mul,map_pow,e]
  exact relation _

end
