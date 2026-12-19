import SL3.Section3_4.PairOrders

/-! 定理38の2変数への帰着。行列式が p 乗根となる部分群上で、
A を det(A)^((p-1)/2) A に移す。可換性はこの操作で変わらない。 -/
open Matrix MatrixGroups Subgroup
noncomputable section

def sl3DetPart (H : Subgroup SL3BlockGL) (p : ℕ) :=
  H ⊓ ((powMonoidHom p).comp (GeneralLinearGroup.det : SL3BlockGL →* ℂˣ)).ker

theorem sl3DetPower {H : Subgroup SL3BlockGL} {p : ℕ} (a : sl3DetPart H p) :
    a.val.val.det ^ p = 1 :=
  congrArg Units.val (show GeneralLinearGroup.det a.val ^ p = 1 from a.property.2)

def sl3DropDet (H : Subgroup SL3BlockGL) {p : ℕ} (hp : p = 5 ∨ p = 7) :
    sl3DetPart H p →* SL(2, ℂ) where
  toFun a := ⟨a.val.val.det^(p/2) • a.val.val,by
    rw [det_smul,Fintype.card_fin,← pow_mul,← pow_succ,
      show p/2*2+1 = p by omega,sl3DetPower a]⟩
  map_one' := by
    apply Subtype.ext
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).det^(p/2) • 1 = 1
    rw [det_one,one_pow,one_smul]
  map_mul' a b := by
    apply Subtype.ext
    change (a.val.val*b.val.val).det^(p/2) • (a.val.val*b.val.val) =
      (a.val.val.det^(p/2) • a.val.val) * (b.val.val.det^(p/2) • b.val.val)
    rw [det_mul,mul_pow,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem sl3PairGL2 (H : Subgroup SL3BlockGL) [Finite H] {p : ℕ} (hp : p = 5 ∨ p = 7)
    {x y : SL3BlockGL} (a : x ∈ H) (b : y ∈ H) (hx : x^p = 1) (hy : y^p = 1)
    (ne : x*y ≠ y*x) :
    p = 5 ∧ (x.val.det ≠ 1 → 600 ∣ Nat.card (sl3DetPart H p)) ∧ ∃ w ∈ H, orderOf w = 6 ∧ w.val.det = 1 := by
  let D := sl3DetPart H p
  have le : D ≤ H := inf_le_left
  have : Finite D := Finite.of_injective _ (Subgroup.inclusion_injective le)
  have mem (g : SL3BlockGL) (m : g ∈ H) (u : g^p = 1) : g ∈ D := by
    refine ⟨m,?_⟩
    change GeneralLinearGroup.det g ^ p = 1
    rw [← map_pow,u,map_one]
  let X : D := ⟨x,mem _ a hx⟩
  let Y : D := ⟨y,mem _ b hy⟩
  let f := sl3DropDet H hp
  let F := f.rangeRestrict
  have : Finite f.range := Finite.of_surjective F f.rangeRestrict_surjective
  have nc : F X * F Y ≠ F Y * F X := by
    intro e
    apply ne
    apply Units.ext
    have t := congrArg (fun k : f.range => k.val.val) e
    change (x.val.det^(p/2) • x.val) * (y.val.det^(p/2) • y.val) =
      (y.val.det^(p/2) • y.val) * (x.val.det^(p/2) • x.val) at t
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,
      mul_comm (y.val.det^(p/2))] at t
    have nz := mul_ne_zero (pow_ne_zero (p/2) (GeneralLinearGroup.det_ne_zero x))
      (pow_ne_zero (p/2) (GeneralLinearGroup.det_ne_zero y))
    exact (smul_right_injective _ nz) t
  obtain ⟨five,⟨iso⟩,w,ow⟩ := sl3PairSL2 f.range hp (F X) (F Y)
    (by rw [← map_pow,show X^p = 1 from Subtype.ext hx,map_one])
    (by rw [← map_pow,show Y^p = 1 from Subtype.ext hy,map_one]) nc
  have big (nx : x.val.det ≠ 1) : 600 ∣ Nat.card D := by
    let d := GeneralLinearGroup.det.comp D.subtype
    apply sl3BinaryLift (iso.toMonoidHom.comp F) (iso.surjective.comp f.rangeRestrict_surjective) d
    · intro k
      rw [← five]
      exact k.property.2
    exact ⟨X,fun e => nx (congrArg Units.val e)⟩
  obtain ⟨g,rfl⟩ := f.rangeRestrict_surjective w
  have d : (g^p).val.val.det = 1 := by
    change (g.val.val ^ p).det = 1
    rw [det_pow,sl3DetPower g]
  have lift : sl3Lift2 (f (g^p)) = (g^p).val := by
    apply Units.ext
    change (g^p).val.val.det^(p/2) • (g^p).val.val = (g^p).val.val
    rw [d,one_pow,one_smul]
  refine ⟨five,big,(g^p).val,le (g^p).property,?_,d⟩
  rw [← lift,orderOf_injective sl3Lift2 SpecialLinearGroup.toGL_injective]
  change orderOf (f.range.subtype (F (g^p))) = 6
  rw [orderOf_injective _ f.range.subtype_injective,map_pow,orderOf_pow,ow,five]
  decide

end
