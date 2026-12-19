import SL3.Common.PerfectReduction
import SL3.Section3_3.FourTriangles
import SL3.Section3_5.ColeSylow
import SL3.Section3_5.SimpleQuotient

/-! §3.5.3 位数360の単純商の Sylow 3 部分群とその逆像。 -/
open Subgroup Matrix
open scoped commutatorElement
noncomputable section

theorem sl3ValentinerIndex {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    [Group.IsPerfect Γ] (c : Nat.card Γ = 360) (P : Sylow 3 Γ) :
    (normalizer (P : Set Γ)).index = 10 := by
  let N := normalizer (P : Set Γ)
  have cp : Nat.card (P : Subgroup Γ) = 9 :=
    sl3ColeCard (k:=2) P (by rw [c]; decide) (by rw [c]; decide)
  have nt : N ≠ ⊤ := by
    intro h
    have : (P : Subgroup Γ).Normal := normalizer_eq_top_iff.mp h
    rcases Subgroup.Normal.eq_bot_or_eq_top (P : Subgroup Γ) with e|e
    · rw [e,card_bot] at cp; contradiction
    · rw [e,card_top,c] at cp; contradiction
  have low : 5 ≤ N.index := by
    by_contra! h
    have v := (sl3IndexBound N nt).trans (Nat.factorial_le (show N.index ≤ 4 by omega))
    rw [c] at v
    contradiction
  have d := P.card_dvd_index
  have i := P.toSubgroup.card_mul_index
  rw [cp,c] at i
  rw [show P.toSubgroup.index = 40 by omega,P.card_eq_index_normalizer] at d
  have hi := Nat.le_of_dvd (by decide : 0 < 40) d
  have r : Nat.card (Sylow 3 Γ) % 3 = 1 := card_sylow_modEq_one 3 Γ
  rw [P.card_eq_index_normalizer] at r
  have table : ∀ j : Fin 41, 5 ≤ j.val → j.val ∣ 40 → j.val%3 = 1 →
      j.val = 10 ∨ j.val = 40 := by decide
  rcases table ⟨N.index,Nat.lt_succ_of_le hi⟩ low d r with e|e
  · exact e
  change N.index = 40 at e
  have m := N.index_mul_card
  rw [e,c] at m
  have eq : P.toSubgroup = N := Subgroup.eq_of_le_of_card_ge le_normalizer (by omega)
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=3) cp
  have cent : normalizer (P : Set Γ) ≤ centralizer (P : Set Γ) := by
    change N ≤ _
    rw [← eq]
    intro x hx
    exact mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (mul_comm' (⟨y,hy⟩ : P.toSubgroup) ⟨x,hx⟩)
  have t := MonoidHom.not_dvd_card_ker_transferSylow P cent
  have ker : (MonoidHom.transferSylow P cent).ker = ⊤ := top_unique
    (fun _ _ => Group.Abelianization.commutator_le_ker _ Group.IsPerfect.mem_commutator)
  rw [ker,card_top,c] at t
  contradiction

-- 共通固有直線上では交換子は恒等的に作用する。
theorem sl3ScalarDerivedIrreducible {K : Subgroup SL3C} [Finite K]
    (z : ⁅K,K⁆ ≤ sl3Center) (ne : ⁅K,K⁆ ≠ ⊥) : ¬ sl3Reducible K := by
  intro red
  obtain ⟨v,nv,hv⟩ := sl3Eigenvector_of_reducible K red
  apply ne
  apply bot_unique
  apply commutator_le.mpr
  intro x hx y hy
  obtain ⟨a,ha⟩ := hv x hx
  obtain ⟨b,hb⟩ := hv y hy
  have act : (x*y).val *ᵥ v = (y*x).val *ᵥ v := by
    change (x.val*y.val) *ᵥ v = (y.val*x.val) *ᵥ v
    rw [← mulVec_mulVec,← mulVec_mulVec,hb,ha,mulVec_smul,mulVec_smul,ha,hb,smul_comm]
  let w := (y*x).val *ᵥ v
  have nw : w ≠ 0 := by
    intro e
    have u := congrArg (fun t => ((y*x)⁻¹).val *ᵥ t) e
    simp [w,mulVec_mulVec,← Matrix.SpecialLinearGroup.coe_mul,nv] at u
  have fixed : (⁅x,y⁆ : SL3C).val *ᵥ w = w := by
    unfold w
    rw [mulVec_mulVec,← Matrix.SpecialLinearGroup.coe_mul,
      show ⁅x,y⁆ * (y*x) = x*y by rw [commutatorElement_def]; group,act]
  obtain ⟨i,_,e⟩ := (sl3Example45 _).mp (z (commutator_mem_commutator hx hy))
  rw [← e] at fixed
  have eq : sl3Omega^i = 1 := by
    apply smul_left_injective ℂ nw
    ext j
    simpa [scalar,mulVec_diagonal] using congrFun fixed j
  exact Subtype.ext (by rw [← e,eq,map_one]; rfl)

-- 交換子がスカラーなら、各元と中心が生成する可換群を使って原始性を除外できる。
theorem sl3ScalarDerivedImprimitive {D : Subgroup SL3C} [Finite D]
    (z : ⁅D,D⁆ ≤ sl3Center) (ne : ⁅D,D⁆ ≠ ⊥) : sl3Imprimitive D := by
  have ir := sl3ScalarDerivedIrreducible z ne
  refine ⟨ir,?_⟩
  by_contra h
  exact sl3Derived_nonscalar (G := D) ⟨ir,h⟩ z

theorem sl3ValentinerRotate {H : Subgroup SL3C} (lo : sl3C' ≤ H)
    (hi : H ≤ sl3G) (c : Nat.card H = 108) : ∃ y ∈ sl3G, sl3E ≤ sl3Conjugate H y := by
  have := sl3FiniteCard c (by decide)
  apply sl3RotateV_of_not_le lo
  intro m
  obtain ⟨K,k,le⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two H
    (show 2^2 ∣ Nat.card H by rw [c]; decide)
  have d : K ≤ sl3D' := by
    intro x hx
    have p : (⟨x,hx⟩ : K)^Nat.card K = 1 := pow_card_eq_one'
    rw [k] at p
    have u : x^4 = 1 := congrArg Subtype.val p
    have inv : (x^3)⁻¹ = x := inv_eq_of_mul_eq_one_right (by rw [← pow_succ,u])
    exact m ⟨le hx,inv ▸ sl3F.inv_mem (sl3FG.2.1 x (hi (le hx)))⟩
  have t := Subgroup.card_dvd_of_le d
  rw [k,sl3D_card] at t
  contradiction

theorem sl3ValentinerSylow {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]
    (z : sl3Center ≤ G) [IsSimpleGroup (G ⧸ sl3Scalars G)]
    (c : Nat.card (G ⧸ sl3Scalars G) = 360) :
    ∃ A : SL3C, sl3E ≤ sl3Conjugate G A := by
  let q := QuotientGroup.mk' (sl3Scalars G)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  let P : Sylow 3 (G ⧸ sl3Scalars G) := Classical.arbitrary _
  let K := P.toSubgroup.comap q
  let H := normalizer (K : Set G)
  let D := K.map G.subtype
  let B := H.map G.subtype
  have cp : Nat.card P.toSubgroup = 9 :=
    sl3ColeCard (k:=2) P (by rw [c]; decide) (by rw [c]; decide)
  have cg : Nat.card G = 1080 := (sl3CentralOrder G z).trans (by rw [c])
  have ik : K.index = 40 := by
    have i := P.toSubgroup.card_mul_index
    rw [cp,c] at i
    rw [show K.index = P.toSubgroup.index from index_comap_of_surjective _ sur]
    omega
  have cd : Nat.card D = 3^3 := by
    have i := K.index_mul_card
    rw [ik,cg] at i
    unfold D
    rw [card_map_of_injective G.subtype_injective]
    omega
  have cb : Nat.card B = 108 := by
    have ih : H.index = 10 := by
      unfold H K
      rw [← comap_normalizer_eq_of_surjective _ sur,index_comap_of_surjective _ sur]
      exact sl3ValentinerIndex c P
    have i := H.index_mul_card
    rw [ih,cg] at i
    unfold B
    rw [card_map_of_injective G.subtype_injective]
    omega
  have ab := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=3) cp
  have scalarD : ⁅D,D⁆ ≤ sl3Center := by
    unfold D
    rw [← Subgroup.map_commutator,map_le_iff_le_comap]
    apply commutator_le.mpr
    intro x hx y hy
    change ⁅x,y⁆ ∈ sl3Scalars G
    rw [← QuotientGroup.ker_mk' (sl3Scalars G),MonoidHom.mem_ker]
    change q ⁅x,y⁆ = 1
    have u : q x * q y = q y * q x :=
      congrArg Subtype.val (mul_comm' (⟨q x,hx⟩ : P.toSubgroup) ⟨q y,hy⟩)
    rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,u,mul_inv_cancel_right,mul_inv_cancel]
  have ne : ⁅D,D⁆ ≠ ⊥ := by
    intro h
    have t := commutator_eq_bot_iff_le_centralizer.mp h
    have : IsMulCommutative K := IsMulCommutative.of_comm fun x y =>
      Subtype.ext (G.subtype_injective (mem_centralizer_iff.mp
        (t (show G.subtype y.val ∈ D from mem_map_of_mem _ y.property)) _
        (mem_map_of_mem _ x.property)))
    have bad := sl3TransferIndex z K
    rw [ik] at bad
    contradiction
  have := sl3FiniteCard cd (by decide)
  have im := sl3ScalarDerivedImprimitive scalarD ne
  obtain ⟨A,e⟩ := sl3FourTriangleCore im scalarD ne
  have lo : sl3C' ≤ sl3Conjugate B A := by
    rw [← e]
    exact map_mono (map_mono le_normalizer)
  have up : sl3Conjugate B A ≤ sl3G := by
    rw [← sl3HessianNormalizer]
    unfold sl3CN
    rw [← e]
    unfold sl3Conjugate
    rw [← Subgroup.map_normalizer_eq_of_bijective _ (MulAut.conj A).bijective]
    apply map_mono
    apply le_normalizer_iff.mpr
    rintro _ ⟨g,hg,rfl⟩ _ ⟨x,hx,rfl⟩
    exact ⟨_,(mem_normalizer_iff.mp hg x).mp hx,rfl⟩
  obtain ⟨y,_,le⟩ := sl3ValentinerRotate lo up
    ((card_map_of_injective (MulAut.conj A).injective).trans cb)
  rw [sl3Conjugate_mul] at le
  exact ⟨_,le.trans (map_mono (map_subtype_le H))⟩
