import SL3.Common.Extensions
import SL3.Section3_1.BlockFamilies
import SL2.Section2_4.BinaryDihedral

/-! §3.1.2　行列式の位数から巡回拡大の指数を求める。 -/
open Matrix MatrixGroups Subgroup Complex
noncomputable section

theorem sl3DetExtension {Γ Δ : Type} [Group Γ] [Group Δ] (f : Γ →* Δ)
    {K G : Subgroup Γ} {x : Γ} {p : ℕ}
    (h : G = K ⊔ zpowers x) (hn : x ∈ normalizer (K : Set Γ))
    (hp : x^p ∈ K) (hk : ∀ {a}, a ∈ K → f a = 1) (ho : orderOf (f x) = p) :
    Nat.card G = p * Nat.card K := by
  classical
  have le : K ≤ G := h.symm ▸ le_sup_left
  have xm : x ∈ G := by rw [h]; exact zpowers_le.mp le_sup_right
  let t : G := ⟨x,xm⟩
  let N := K.subgroupOf G
  have : N.Normal := (normal_subgroupOf_iff_le_normalizer le).mpr
    (by rw [h]; exact sup_le le_normalizer (zpowers_le.mpr hn))
  let q := QuotientGroup.mk' N
  have ord : orderOf (q t) = p := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
    · rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hp
    · have m : x ^ orderOf (q t) ∈ K :=
        (QuotientGroup.eq_one_iff (t ^ orderOf (q t))).mp
          (show q _ = 1 by rw [map_pow, pow_orderOf_eq_one])
      rw [← ho, orderOf_dvd_iff_pow_eq_one, ← map_pow]
      exact hk m
  have gen : N ⊔ zpowers t = ⊤ := by
    apply Subgroup.map_injective G.subtype_injective
    rw [Subgroup.map_sup,map_subgroupOf_eq_of_le le,MonoidHom.map_zpowers,Subgroup.map_top,range_subtype]
    exact h.symm
  have allq : zpowers (q t) = ⊤ := by
    have e := congrArg (Subgroup.map q) gen
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,Subgroup.map_top,
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)] at e
    have b : N.map q = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨g,hg,rfl⟩
      exact (QuotientGroup.eq_one_iff g).mpr hg
    rwa [b,bot_sup_eq] at e
  have c := Nat.card_zpowers (q t)
  rw [allq,card_top,ord] at c
  rw [card_eq_card_quotient_mul_card_subgroup N,c]
  exact congrArg (p * ·) (Nat.card_congr (subgroupOfEquivOfLe le).toEquiv)

abbrev sl3Lift2 : SL(2, ℂ) →* SL3BlockGL := SpecialLinearGroup.toGL

theorem sl3LiftDet (a : SL(2, ℂ)) : GeneralLinearGroup.det (sl3Lift2 a) = 1 :=
  Units.ext a.property

theorem sl3ScalarHalf {p : ℕ} (hp : 0 < p) :
    sl3Scalar2 (2*p)^p = sl3Lift2 (-1) := by
  have r : sl3Root (2*p)^p = -1 := by
    unfold sl3Root
    rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    push_cast
    congr 1
    field_simp
    exact div_self (by exact_mod_cast hp.ne')
  unfold sl3Scalar2
  rw [← map_pow]
  apply Units.ext
  rw [GeneralLinearGroup.coe_scalar, Units.val_pow_eq_pow_val]
  change Matrix.scalar (Fin 2) (sl3Root (2*p)^p) = _
  rw [r]
  change Matrix.scalar (Fin 2) (-1 : ℂ) = -1
  ext u v; fin_cases u <;> fin_cases v <;> simp

theorem sl3ScalarDetOrder {p : ℕ} (hp : 0 < p) :
    orderOf (GeneralLinearGroup.det (sl3Scalar2 (2*p))) = p := by
  rw [sl3Scalar2, GeneralLinearGroup.det_scalar, Fintype.card_fin]
  have r : IsPrimitiveRoot (sl3Root (2*p)) (2*p) :=
    Complex.isPrimitiveRoot_exp _ (by omega)
  rw [← orderOf_injective (Units.coeHom ℂ) Units.val_injective]
  exact (IsPrimitiveRoot.pow (by omega) r (a := 2) (b := p) rfl).eq_orderOf.symm

theorem sl3BlockExtension {K : Subgroup SL(2, ℂ)} [Finite K]
    {G : Subgroup SL3BlockGL} {p : ℕ} (hp : 0 < p) (a : SL(2, ℂ))
    (h : G = K.map sl3Lift2 ⊔ zpowers (sl3Lift2 a * sl3Scalar2 (2*p)))
    (hn : ∀ b ∈ K, a*b*a⁻¹ ∈ K) (ha : a^p ∈ K) (neg : -1 ∈ K) :
    Nat.card G = p * Nat.card K := by
  let x := sl3Lift2 a * sl3Scalar2 (2*p)
  have c (b : SL3BlockGL) : Commute (sl3Scalar2 (2*p)) b :=
    GeneralLinearGroup.scalar_commute _ _
  have : Finite (K.map sl3Lift2) := Finite.of_injective _ (K.equivMapOfInjective sl3Lift2 SpecialLinearGroup.toGL_injective).symm.injective
  have norm : x ∈ normalizer (K.map sl3Lift2 : Set SL3BlockGL) := by
    rw [mem_normalizer_iff_map_conj_eq]
    apply Subgroup.eq_of_le_of_card_ge
    · rintro _ ⟨_,⟨b,hb,rfl⟩,rfl⟩
      refine ⟨_,hn b hb,?_⟩
      change _ = x * sl3Lift2 b * x⁻¹
      unfold x
      rw [map_mul,map_mul,map_inv, _root_.mul_inv_rev, mul_assoc (sl3Lift2 a) (sl3Scalar2 _),
        (c _).eq]
      group
    · exact le_of_eq (Subgroup.card_map_of_injective (f := (↑(MulAut.conj x) : SL3BlockGL →* SL3BlockGL)) (MulAut.conj x).injective).symm
  rw [← Subgroup.card_map_of_injective (K := K) (f := sl3Lift2) SpecialLinearGroup.toGL_injective]
  apply sl3DetExtension GeneralLinearGroup.det h norm
  · rw [((c _).symm).mul_pow,sl3ScalarHalf hp,← map_pow,← map_mul]
    exact mem_map_of_mem _ (K.mul_mem ha neg)
  · rintro _ ⟨b,_,rfl⟩
    exact sl3LiftDet b
  · rw [map_mul, sl3LiftDet, one_mul, sl3ScalarDetOrder hp]

end
