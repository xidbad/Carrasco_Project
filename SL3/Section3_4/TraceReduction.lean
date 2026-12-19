import SL3.Section3_4.NormalPowers
import SL3.Section3_4.TraceOrders
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-! 定理36。代数的整数の剰余環にトレースを移し、全ての右移動を
固定する正規部分群を用いる。行列の各成分の整性は必要ない。 -/
open Matrix Subgroup
noncomputable section
namespace SL3Reduction
abbrev R := integralClosure ℤ ℂ

theorem residue (p : ℕ) [hp : Fact p.Prime] :
    ∃ Q : Ideal R, Q.IsPrime ∧ (p : R ⧸ Q) = 0 := by
  let P := Ideal.span ({(p : ℤ)} : Set ℤ)
  have pr : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)
  have : P.IsPrime := (Ideal.span_singleton_prime pr.ne_zero).mpr pr
  obtain ⟨Q,h,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := R) P
    (by intro x hx; have e := (FaithfulSMul.algebraMap_injective ℤ R) (show algebraMap ℤ R x = algebraMap ℤ R 0 by rw [map_zero]; exact hx); rw [e]; exact P.zero_mem)
  refine ⟨Q,h,?_⟩
  have m : (p : ℤ) ∈ Q.under ℤ := e.symm ▸ (Ideal.subset_span (by simp) : (p : ℤ) ∈ P)
  change algebraMap ℤ R (p : ℤ) ∈ Q at m
  simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr m)

variable {G : Subgroup SL3C} [Finite G]

theorem spectrum (g : G) :
    ∃ (P : SL3C) (a : Fin 3 → R), (P*g.val*P⁻¹).val = diagonal (fun i => (a i : ℂ)) := by
  have le := zpowers_le.mpr g.property
  have : Finite (zpowers g.val) := Finite.of_injective _ (Subgroup.inclusion_injective le)
  obtain ⟨P,h⟩ := sl3SimultaneousDiagonal (G:=zpowers g.val) (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ((Commute.refl g.val).zpow_left i |>.zpow_right j).eq)
  obtain ⟨a,e⟩ := h _ (mem_zpowers g.val)
  have integral (i : Fin 3) : IsIntegral ℤ (a i) := by
    have q : (MulAut.conj P g.val)^(Nat.card G) = 1 := by
      rw [← map_pow,← G.coe_pow,pow_card_eq_one',G.coe_one,map_one]
    have t := congrArg (fun x : SL3C => x.val i i) q
    change ((P*g.val*P⁻¹)^(Nat.card G)).val i i = (1 : SL3C).val i i at t
    simp only [SpecialLinearGroup.coe_pow,e,diagonal_pow,diagonal_apply_eq,Pi.pow_apply,SpecialLinearGroup.coe_one,one_apply_eq] at t
    exact IsIntegral.of_pow (Nat.card_pos (α := G)) (by rw [t]; exact isIntegral_one)
  exact ⟨P,fun i => ⟨a i,integral i⟩,e⟩

def tr (g : G) : R := ⟨sl3Tr g.val,by
  obtain ⟨P,a,e⟩ := spectrum g
  rw [← sl3TrConj P,sl3Tr,e,trace_diagonal,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]; exact (a 0).property.add ((a 1).property.add (a 2).property)⟩

variable {F : Type} [CommRing F] [IsDomain F] (f : R →+* F)

def ker (G : Subgroup SL3C) [Finite G] : Subgroup G where
  carrier := {x | ∀ y : G, f (tr (x*y)) = f (tr y)}
  one_mem' := by intro y; rw [one_mul]
  mul_mem' := by intro a b ha hb y; rw [mul_assoc,ha,hb]
  inv_mem' := by intro a ha y; simpa using (ha (a⁻¹*y)).symm

theorem cyclic (x y : G) : tr (x*y) = tr (y*x) := by
  apply Subtype.ext
  exact trace_mul_comm x.val.val y.val.val

instance normal : (ker f G).Normal where
  conj_mem x hx g := by
    intro y
    rw [mul_assoc,mul_assoc,cyclic g,mul_assoc x,hx,cyclic, mul_inv_cancel_left]

theorem coeff (g : G) {P : SL3C} {a : Fin 3 → R}
    (e : (P*g.val*P⁻¹).val = diagonal (fun i => (a i : ℂ))) :
    tr g = a 0 + (a 1 + a 2) ∧ tr g⁻¹ = a 1*a 2 + (a 0*a 2 + a 0*a 1) ∧
    a 0*a 1*a 2 = 1 := by
  have t := (P*g.val*P⁻¹).property
  rw [e,det_diagonal] at t
  refine ⟨Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_⟩
  · change sl3Tr g.val = _
    rw [← sl3TrConj P,sl3Tr,e,trace_diagonal]
    simp [Fin.sum_univ_succ]
  · change sl3Tr g.val⁻¹ = _
    rw [← sl3TrConj P,show P*g.val⁻¹*P⁻¹ = (P*g.val*P⁻¹)⁻¹ by group]
    change (P*g.val*P⁻¹).val.adjugate.trace = _
    rw [e,adjugate_fin_three]
    simp [trace,Fin.sum_univ_succ]
  · simpa [Fin.prod_univ_succ,mul_assoc] using t

theorem root {x : G} (hx : x ∈ ker f G) {P : SL3C} {a : Fin 3 → R}
    (e : (P*x.val*P⁻¹).val = diagonal (fun i => (a i : ℂ))) (i : Fin 3) :
    f (a i) = 1 := by
  have three (y : G) (hy : y ∈ ker f G) : f (tr y) = 3 := by
    have t : tr (1 : G) = 3 := Subtype.ext (by change sl3Tr 1 = R.subtype 3; rw [map_ofNat]; simp [sl3Tr])
    simpa only [mul_one,t,map_ofNat] using hy 1
  obtain ⟨u,v,w⟩ := coeff x e
  have b := three x hx
  have c := three _ ((ker f G).inv_mem hx)
  rw [u,map_add,map_add] at b
  rw [v,map_add,map_add,map_mul,map_mul,map_mul] at c
  have d := congrArg f w
  rw [map_mul,map_mul,map_one] at d
  apply sub_eq_zero.mp
  apply (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
  fin_cases i
  · change (f (a 0) - 1)^3 = 0
    linear_combination f (a 0)^2 * b - f (a 0) * c + d
  · change (f (a 1) - 1)^3 = 0
    linear_combination f (a 1)^2 * b - f (a 1) * c + d
  · change (f (a 2) - 1)^3 = 0
    linear_combination f (a 2)^2 * b - f (a 2) * c + d

omit [Finite G] in
theorem eigenPow {x : G} {P : SL3C} {a : Fin 3 → R}
    (e : (P*x.val*P⁻¹).val = diagonal (fun i => (a i : ℂ))) {n : ℕ}
    (h : x^n = 1) (i : Fin 3) : a i ^ n = 1 := by
  have q : (P*x.val*P⁻¹)^n = 1 := by
    change (MulAut.conj P x.val)^n = 1
    rw [← map_pow,← G.coe_pow,h,G.coe_one,map_one]
  apply Subtype.ext
  have t := congrArg (fun g : SL3C => g.val i i) q
  simp only [SpecialLinearGroup.coe_pow,e,diagonal_pow,diagonal_apply_eq,Pi.pow_apply,
    SpecialLinearGroup.coe_one,one_apply_eq] at t
  simpa using t

theorem pgroup (p : ℕ) [hp : Fact p.Prime] [CharP F p] : IsPGroup p (ker f G) := by
  apply IsPGroup.of_card
  apply Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
  intro q hq dq
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' q dq
  let x : G := g.val
  obtain ⟨P,a,e⟩ := spectrum x
  have pow : x^q = 1 := congrArg (ker f G).subtype (show g^q = 1 by rw [← hg,pow_orderOf_eq_one])
  by_contra ne
  have eq (i : Fin 3) : a i = 1 := by
    by_contra h
    have t := geom_sum_mul (a i) q
    rw [eigenPow e pow,sub_self] at t
    have z := congrArg f ((mul_eq_zero.mp t).resolve_right (sub_ne_zero.mpr h))
    have zero : (q : F) = 0 := by
      simpa [map_sum,root f g.property e i] using z
    exact ne ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp ((CharP.cast_eq_zero_iff F p q).mp zero)).symm
  have u : MulAut.conj P x.val = 1 := by
    apply Subtype.ext
    change (P*x.val*P⁻¹).val = _
    simp [e,eq]
  have one : g = 1 := Subtype.ext (Subtype.ext ((MulAut.conj P).injective (u.trans (map_one _).symm)))
  rw [one,orderOf_one] at hg
  exact hq.ne_one hg.symm

theorem recurrence (x y : G) :
    tr (x^3*y) - tr x * tr (x^2*y) + tr x⁻¹ * tr (x*y) - tr y = 0 := by
  obtain ⟨P,a,e⟩ := spectrum x
  obtain ⟨b,c,d⟩ := coeff x e
  let m := (P*y.val*P⁻¹).val
  have expansion (n : ℕ) : (tr (x^n*y) : ℂ) =
      ∑ i, (a i : ℂ)^n * m i i := by
    change sl3Tr (x.val^n*y.val) = _
    rw [← sl3TrConj P,show P*(x.val^n*y.val)*P⁻¹ = (P*x.val*P⁻¹)^n*(P*y.val*P⁻¹) by
      change MulAut.conj P (x.val^n*y.val) = _
      rw [map_mul,map_pow]; rfl,sl3Tr,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_pow,e,
      diagonal_pow]
    simp [trace,m]
  rw [b,c]
  apply Subtype.ext
  have u := expansion 1
  have v := expansion 0
  rw [pow_one] at u
  rw [pow_zero,one_mul] at v
  have w := congrArg (fun r : R => (r : ℂ)) d
  simp only [Subalgebra.coe_mul,Subalgebra.coe_add,Subalgebra.coe_sub,Subalgebra.coe_zero,
    Subalgebra.coe_one,expansion 3,expansion 2,u,v,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero] at w ⊢
  simp only [show (0 : Fin 2).succ = 1 from rfl,show (0 : Fin 1).succ = 1 from rfl,
    show (1 : Fin 2).succ = 2 from rfl]
  linear_combination (m 0 0 + m 1 1 + m 2 2)*w

theorem reduced (p : ℕ) [Fact p.Prime] [CharP F p] (x : G) {n : ℕ}
    (h : x^(p^n) = 1) (y : G) :
    f (tr (x^3*y)) - 3 * f (tr (x^2*y)) + 3 * f (tr (x*y)) - f (tr y) = 0 := by
  obtain ⟨P,a,e⟩ := spectrum x
  obtain ⟨b,c,_⟩ := coeff x e
  have r (i : Fin 3) : f (a i) = 1 := by
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp
    rw [sub_pow_char_pow _ _ n (p := p),← map_pow,eigenPow e h,map_one,one_pow,sub_self]
  have t := congrArg f (recurrence x y)
  rw [b,c] at t
  simpa only [map_add,map_sub,map_mul,map_zero,r,mul_one,show (1:F)+(1+1) = 3 by ring] using t

theorem liftPower (p k : ℕ) [hp : Fact p.Prime] (x : G)
    (h : ∀ (F : Type) [CommRing F] [IsDomain F] [CharP F p] (f : R →+* F),
      x^k ∈ ker f G) : sl3NormalPower G p (x.val^k) := by
  obtain ⟨Q,hQ,z⟩ := residue p
  have : CharP (R ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr z
  let f := Ideal.Quotient.mk Q
  exact ⟨ker f G,inferInstance,pgroup f p,x^k,h _ f,rfl⟩

theorem eight (x : G) (h : x^8 = 1) : sl3NormalPower G 2 (x.val^4) := by
  apply liftPower 2 4 x
  intro F _ _ _ f y
  have a := reduced f 2 x (n := 3) h y
  have b := reduced f 2 x (n := 3) h (x*y)
  rw [← mul_assoc,← pow_succ,← mul_assoc,← pow_succ,← mul_assoc,← sq] at b
  have t : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  linear_combination a + b + (f (tr (x^3*y)) - f (tr (x*y))) * t

theorem twentySeven (x : G) (h : x^27 = 1) : sl3NormalPower G 3 (x.val^3) := by
  apply liftPower 3 3 x
  intro F _ _ _ f y
  have a := reduced f 3 x (n := 3) h y
  have t : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  rw [t,zero_mul,zero_mul,sub_zero,add_zero] at a
  exact sub_eq_zero.mp a

theorem four (x : G) (P : SL3C)
    (e : (P*x.val*P⁻¹).val = diagonal ![Complex.I,Complex.I,-1]) :
    sl3NormalPower G 2 (x.val^2) := by
  let j : R := ⟨Complex.I,IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [Complex.I_sq]; exact isIntegral_one.neg)⟩
  have rel (y : G) : tr (x^2*y) + tr (x*y) = j * (tr (x*y) + tr y) := by
    let m := (P*y.val*P⁻¹).val
    have expansion (n : ℕ) : (tr (x^n*y) : ℂ) =
        ∑ i, (![Complex.I,Complex.I,-1] : Fin 3 → ℂ) i ^ n * m i i := by
      change sl3Tr (x.val^n*y.val) = _
      rw [← sl3TrConj P,show P*(x.val^n*y.val)*P⁻¹ = (P*x.val*P⁻¹)^n*(P*y.val*P⁻¹) by
        change MulAut.conj P (x.val^n*y.val) = _
        rw [map_mul,map_pow]; rfl,sl3Tr,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_pow,e,
        diagonal_pow]
      simp [trace,m]
    have u := expansion 1
    have v := expansion 0
    rw [pow_one] at u
    rw [pow_zero,one_mul] at v
    apply Subtype.ext
    simp only [Subalgebra.coe_add,Subalgebra.coe_mul,expansion 2,u,v]
    simp [Fin.sum_univ_succ,j]
    ring_nf
    simp [Complex.I_sq]
    ring
  apply liftPower 2 2 x
  intro F _ _ _ f y
  have sq : j^2 = -1 := Subtype.ext (by change Complex.I^2 = (-1 : ℂ); exact Complex.I_sq)
  have t : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have r : f j = 1 := by
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
    rw [sub_sq,← map_pow,sq,map_neg,map_one,t]
    ring
  have a := congrArg f (rel y)
  rw [map_add,map_mul,map_add,r,one_mul,add_comm (f (tr (x*y)))] at a
  exact add_right_cancel a

end SL3Reduction

theorem sl3TwoInputs (G : Subgroup SL3C) [Finite G] : SL3TwoInputs G where
  thm36Eight g hg o := SL3Reduction.eight (⟨g,hg⟩ : G)
    (Subtype.ext (show g^8 = 1 by rw [← o,pow_orderOf_eq_one]))
  thm36Four g hg P e := SL3Reduction.four (⟨g,hg⟩ : G) P e

theorem sl3NormalTwentySeven {G : Subgroup SL3C} [Finite G] (g : SL3C) (hg : g ∈ G)
    (o : orderOf g = 27) : sl3NormalPower G 3 (g^3) :=
  SL3Reduction.twentySeven (⟨g,hg⟩ : G)
    (Subtype.ext (show g^27 = 1 by rw [← o,pow_orderOf_eq_one]))

end
