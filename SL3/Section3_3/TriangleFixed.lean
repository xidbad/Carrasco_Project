import Mathlib.GroupTheory.Sylow
import SL3.Common.Pair
import SL3.Section3_3.HessianChain

/-! §3.3 p.42. 4個の三角形のうち一つが固定される場合の排除。 -/
open Matrix Subgroup
open scoped Pointwise
noncomputable section

-- D′ と U の生成する群は基底直線系を置換する。
theorem sl3DULines : sl3LineSystem (sl3D' ⊔ zpowers sl3U) := by
  let b : SL3Basis := Pi.basisFun ℂ (Fin 3)
  have q : sl3OnLines b sl3MinusSwap := by
    refine ⟨sl3Sigma,fun i => ⟨-1,by norm_num,?_⟩⟩
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [sl3MinusSwap,sl3Q,b,Pi.basisFun_apply,Pi.single_apply,mulVec,dotProduct,
        sl3Sigma,Equiv.swap_apply_def]
  have u : sl3OnLines b sl3U := by
    have a : sl3Epsilon ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have c : sl3Omega ≠ 0 := Complex.exp_ne_zero _
    refine ⟨1,fun i => ⟨![sl3Epsilon,sl3Epsilon,sl3Epsilon*sl3Omega] i,?_,?_⟩⟩
    · fin_cases i <;> simp [a,c]
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [sl3U,b,Pi.basisFun_apply,Pi.single_apply,mulVec,dotProduct]
  refine ⟨b,fun g hg => ?_⟩
  obtain ⟨i,_,d,hd,rfl⟩ := sl3DU.2.2 _ hg
  obtain ⟨j,_,k,hk,rfl⟩ := sl3CD.2.2 _ hd
  exact sl3OnLines_mul (sl3OnLines_mul (sl3COnLines k hk) (sl3OnLines_pow q j))
    (sl3OnLines_pow u i)

/-- ⟨C′,U⟩ は (G) の Sylow 3 部分群である。 -/
theorem sl3IntoCU {x : SL3C} (hx : x ∈ sl3G) (h : x^27 = 1) :
    ∃ y ∈ sl3G, y*x*y⁻¹ ∈ sl3C' ⊔ zpowers sl3U := by
  have := sl3FiniteCard sl3G_card (by decide)
  have le : sl3C' ⊔ zpowers sl3U ≤ sl3G := sup_le sl3CG (zpowers_le.mpr sl3U_mem)
  let K := (sl3C' ⊔ zpowers sl3U).subgroupOf sl3G
  have mult : (Nat.card sl3G).factorization 3 = 4 := by
    rw [sl3G_card]
    have t := Nat.prime_three.pow_dvd_iff_le_factorization (n := 648) (k := 4) (by decide)
    have t' := Nat.prime_three.pow_dvd_iff_le_factorization (n := 648) (k := 5) (by decide)
    have lo := t.mp (by decide)
    have hi := mt t'.mpr (by decide)
    omega
  have card : Nat.card K = 3 ^ (Nat.card sl3G).factorization 3 := by
    rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv,sl3CU.1,sl3C_card,mult]; decide
  let P := Sylow.ofCard K card
  let a : sl3G := ⟨x,hx⟩
  have p : IsPGroup 3 (zpowers a) := by
    intro v
    refine ⟨3,Subtype.ext (orderOf_dvd_iff_pow_eq_one.mp ?_)⟩
    exact (orderOf_dvd_of_mem_zpowers v.property).trans
      (orderOf_dvd_of_pow_eq_one (show a^(3^3) = 1 from Subtype.ext h))
  obtain ⟨Q,hQ⟩ := p.exists_le_sylow
  obtain ⟨y,hy⟩ := MulAction.exists_smul_eq sl3G Q P
  refine ⟨y,y.property,?_⟩
  change y*a*y⁻¹ ∈ (P : Subgroup sl3G)
  rw [← hy]
  change y*a*y⁻¹ ∈ MulAut.conj y • (Q : Subgroup sl3G)
  exact (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨a,hQ (mem_zpowers a),rfl⟩

/-- (G)/(F) で非自明な元は商を生成する。 -/
theorem sl3OutsideF {x : SL3C} (m : x ∈ sl3G) (out : x ∉ sl3F) :
    ∀ g ∈ sl3G, ∃ i : ℕ, g*(x^i)⁻¹ ∈ sl3F := by
  let N := sl3F.subgroupOf sl3G
  have : N.Normal := normal_subgroupOf_of_le_normalizer sl3F_normal_G
  let q := QuotientGroup.mk' N
  let a : sl3G := ⟨x,m⟩
  have e : q a ≠ 1 := fun h => out ((QuotientGroup.eq_one_iff a).mp h)
  have c : (q a)^3 = 1 := by
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (sl3FG.2.1 _ m)
  have := sl3FiniteCard sl3G_card (by decide)
  have card : Nat.card N = 216 := (Nat.card_congr
    (subgroupOfEquivOfLe sl3HessianChain.2.2.2).toEquiv).trans sl3F_card
  have ord := Subgroup.card_eq_card_quotient_mul_card_subgroup N
  rw [card,sl3G_card] at ord
  have top : zpowers (q a) = ⊤ := by
    apply Subgroup.eq_of_le_of_card_ge le_top
    rw [Subgroup.card_top,Nat.card_zpowers,orderOf_eq_prime c e]; omega
  intro g hg
  let b : sl3G := ⟨g,hg⟩
  obtain ⟨i,_,hi⟩ := sl3PowerRange c e (show q b ∈ zpowers (q a) by rw [top]; trivial)
  exact ⟨i,(QuotientGroup.eq_one_iff (b*(a^i)⁻¹)).mp
    (show q _ = 1 by rw [map_mul,map_inv,map_pow,hi,mul_inv_cancel])⟩

-- H ≤ G かつ H ∩ F ≤ D′ なら H が置換する基底直線系が存在する。
theorem sl3FixedTriangle {H : Subgroup SL3C} (hi : H ≤ sl3G) (h : H ⊓ sl3F ≤ sl3D') :
    sl3LineSystem H := by
  let B := sl3D' ⊔ zpowers sl3U
  have db : sl3D' ≤ B := le_sup_left
  have step (y : SL3C) (m : ∀ g ∈ H, y*g*y⁻¹ ∈ B) : sl3LineSystem H := by
    have le : sl3Conjugate H y ≤ B := by rintro _ ⟨g,hg,rfl⟩; exact m _ hg
    obtain ⟨b,hb⟩ := sl3DULines
    have u := sl3Conjugate_lines (K := sl3Conjugate H y) ⟨b,fun g hg => hb g (le hg)⟩ y⁻¹
    rwa [sl3Conjugate_cancel] at u
  by_cases le : H ≤ sl3F
  · apply step 1
    intro g hg; simpa using db (h ⟨hg,le hg⟩)
  obtain ⟨g,hg,ng⟩ := Set.not_subset.mp le
  have t : g^3 ∈ sl3D' := h ⟨H.pow_mem hg 3,sl3FG.2.1 _ (hi hg)⟩
  have g2 := H.pow_mem hg 2
  have n : g^2 ∉ sl3F := by
    intro u
    have w := sl3DF t
    rw [pow_succ _ 2] at w
    exact ng ((sl3F.mul_mem_cancel_left u).mp w)
  have e : (g^2)^27 = 1 := by
    have v := sl3A_cube (sl3AC.2.1 _ (sl3CD.2.1 _ t))
    simpa only [← pow_mul,show 3*(2*(3*3)) = 2*27 by decide] using v
  obtain ⟨y,hy,ey⟩ := sl3IntoCU (hi g2) e
  have m : MulAut.conj y (g^2) ∈ B := (sup_le_sup_right sl3HessianChain.1 _) ey
  apply step y
  intro k hk
  obtain ⟨i,u⟩ := sl3OutsideF (hi g2) n _ (hi hk)
  have d := h (show k*((g^2)^i)⁻¹ ∈ H ⊓ sl3F from
    ⟨H.mul_mem hk (H.inv_mem (H.pow_mem g2 i)),u⟩)
  have b : MulAut.conj y (k*((g^2)^i)⁻¹) ∈ B :=
    db ((mem_normalizer_iff.mp (sl3D_normal_G hy) _).mp d)
  rw [map_mul,map_inv,map_pow] at b
  exact (B.mul_mem_cancel_right (B.inv_mem (B.pow_mem m i))).mp b

end
