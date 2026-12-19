import SL3.Section3_4.Characters
import SL3.Section3_4.TraceOrders
import SL3.Section3_4.ModelClasses

/-! §3.4.2 p.49　位数168の原始単純群は (I) に共役。 -/
open Subgroup
noncomputable section

theorem sl3TrFour {g : SL3C} (o : orderOf g = 4) (inv : sl3Tr g⁻¹ = sl3Tr g) :
    sl3Tr g = 1 := by
  have sqt := sl3TrTwo (g:=g^2) (by rw [orderOf_pow' _ (by decide : 2 ≠ 0),o]; decide)
  rw [sl3TrSquare,inv] at sqt
  apply sub_eq_zero.mp
  apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
  linear_combination sqt

theorem sl3TrSeven {g : SL3C} (o : orderOf g = 7) (t : sl3Tr (g^2) = sl3Tr g)
    (u : sl3Tr ((g⁻¹)^2) = sl3Tr g⁻¹) (v : sl3Tr (g^3) = sl3Tr g⁻¹) :
    sl3Tr g ^ 2 + sl3Tr g + 2 = 0 ∧ sl3Tr g⁻¹ = -1 - sl3Tr g := by
  rw [sl3TrSquare] at t
  rw [sl3TrSquare,inv_inv] at u
  rw [sl3TrCube] at v
  have ne : sl3Tr g ≠ sl3Tr g⁻¹ := by
    intro h
    have m := sl3TrNeThree o (by decide) h.symm
    rw [← h] at t v
    have z := (mul_eq_zero.mp (show (sl3Tr g - 3) * sl3Tr g = 0 by
      linear_combination t)).resolve_left (sub_ne_zero.mpr m)
    rw [z] at v
    norm_num at v
  have s := (mul_eq_zero.mp (show (sl3Tr g - sl3Tr g⁻¹)*(sl3Tr g + sl3Tr g⁻¹ + 1) = 0 by
    linear_combination t - u)).resolve_left (sub_ne_zero.mpr ne)
  constructor
  · linear_combination t + 2*s
  · linear_combination s

theorem sl3ModelTraceX {f : sl3Model8 →* SL3C} (hf : Function.Injective f) :
    sl3Tr (f sl3X) ^ 2 + sl3Tr (f sl3X) + 2 = 0 ∧
    sl3Tr (f sl3X)⁻¹ = -1 - sl3Tr (f sl3X) := by
  have o : orderOf sl3X = 7 := (orderOf_injective sl3Model8.subtype
    sl3Model8.subtype_injective sl3X).symm.trans sl3X8ord
  have c (a b d : sl3Model8) (e : a*b*a⁻¹ = d) : sl3Tr (f d) = sl3Tr (f b) := by
    rw [← e,map_mul,map_mul,map_inv,sl3TrConj]
  apply sl3TrSeven ((orderOf_injective f hf sl3X).trans o)
  · rw [← map_pow]
    apply c sl3Y
    apply Subtype.ext; simp only [coe_mul,coe_inv,coe_pow,sl3X,sl3Y]; decide
  · rw [← map_inv,← map_pow]
    apply c sl3Y
    apply Subtype.ext; simp only [coe_mul,coe_inv,coe_pow,sl3X,sl3Y]; decide
  · rw [← map_inv,← map_pow]
    apply c sl3Y⁻¹
    apply Subtype.ext; simp only [coe_mul,coe_inv,coe_pow,sl3X,sl3Y]; decide

theorem sl3ModelTraceRest {f : sl3Model8 →* SL3C} (hf : Function.Injective f) :
    sl3Tr (f sl3Inv8) = -1 ∧ sl3Tr (f sl3Y) = 0 ∧ sl3Tr (f (sl3X*sl3Inv8)) = 1 := by
  have o : orderOf sl3Inv8 = 2 := by
    rw [← orderOf_injective sl3Model8.subtype sl3Model8.subtype_injective]
    change orderOf sl3Z8 = 2
    exact orderOf_eq_prime (by decide) (by decide)
  have r : orderOf sl3Y = 3 := (orderOf_injective sl3Model8.subtype
    sl3Model8.subtype_injective sl3Y).symm.trans sl3Y8ord
  refine ⟨sl3TrTwo ((orderOf_injective f hf _).trans o),
    sl3TrThree ((orderOf_injective f hf _).trans r) ?_,
    sl3TrFour ((orderOf_injective f hf _).trans sl3ModelFour) ?_⟩
  · have e : sl3Inv8*sl3Y*sl3Inv8⁻¹ = sl3Y⁻¹ := by
      apply Subtype.ext; simp only [coe_mul,coe_inv,sl3Y,sl3Inv8]; decide
    rw [← map_inv,← e,map_mul,map_mul,map_inv,sl3TrConj]
  · obtain ⟨a,e⟩ := sl3ModelInvFour
    rw [← map_inv,← e,map_mul f (_ * _),map_mul f a,map_inv,sl3TrConj]

theorem sl3ModelMatch {f g : sl3Model8 →* SL3C} (hf : Function.Injective f)
    (hg : Function.Injective g) (eq : sl3Tr (f sl3X) = sl3Tr (g sl3X)) (x : sl3Model8) :
    sl3Tr (f x) = sl3Tr (g x) := by
  obtain ⟨a,b,c⟩ := sl3ModelTraceRest hf
  obtain ⟨d,e,h⟩ := sl3ModelTraceRest hg
  refine sl3ModelClasses (fun y => sl3Tr (f y) = sl3Tr (g y)) ?_ (by simp)
    (a.trans d.symm) (b.trans e.symm) (c.trans h.symm) eq ?_ x
  · intro u v m
    simp only [map_mul,map_inv,sl3TrConj,m]
  · rw [map_inv,map_inv,(sl3ModelTraceX hf).2,(sl3ModelTraceX hg).2,eq]

theorem sl3Simple168 (G : Subgroup SL3C) [Finite G] [IsSimpleGroup G] [Group.IsPerfect G]
    (hp : sl3Primitive G) (c : Nat.card G = 168) :
    sl3UpToBasis G (fun K => K = sl3I) := by
  obtain ⟨e⟩ := sl3Order168Model c
  let f := G.subtype.comp e.symm.toMonoidHom
  let g := sl3I.subtype.comp sl3Model8I.toMonoidHom
  have hf : Function.Injective f := G.subtype_injective.comp e.symm.injective
  have hg : Function.Injective g := sl3I.subtype_injective.comp sl3Model8I.injective
  obtain ⟨a,h⟩ : ∃ a : MulAut sl3Model8, sl3Tr (f sl3X) = sl3Tr (g (a sl3X)) := by
    by_cases t : sl3Tr (f sl3X) = sl3Tr (g sl3X)
    · exact ⟨1,t⟩
    refine ⟨sl3ModelTwist,?_⟩
    rw [sl3ModelTwistX,map_inv,(sl3ModelTraceX hg).2]
    have s := (mul_eq_zero.mp (show (sl3Tr (f sl3X) - sl3Tr (g sl3X)) *
        (sl3Tr (f sl3X) + sl3Tr (g sl3X) + 1) = 0 by
      linear_combination (sl3ModelTraceX hf).1 - (sl3ModelTraceX hg).1)).resolve_left (sub_ne_zero.mpr t)
    linear_combination s
  apply sl3MatchingTrace hp.1 ((e.trans a).trans sl3Model8I)
  intro x
  have t := sl3ModelMatch (g:=g.comp a.toMonoidHom) hf (hg.comp a.injective) h (e x)
  change sl3Tr (e.symm (e x)).val = _ at t
  rw [e.symm_apply_apply] at t
  exact t

end
