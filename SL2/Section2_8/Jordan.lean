import SL2.Section2_2.Construction
import SL2.Section2_8.MaximalAbelian

/-! # §2.8 Jordan の分類（p. 29）共役類ごとの数え上げと群の位数 -/

open MatrixGroups Matrix MulAction Quaternion

noncomputable section

variable (G : Subgroup JordanSL) [Finite G]

/-! ## 4. 共役類と正規化群 -/

/-- 中心化群を共役すると、共役元の中心化群になる。 -/
def jordanConj (a : G) (K : JordanParts G) : JordanParts G :=
  ⟨K.val.map (MulAut.conj a).toMonoidHom, by
    obtain ⟨g,hg,hK⟩ := K.property
    let e := MulAut.conj a
    refine ⟨e g,?_,?_⟩
    · have hr : (e g).val = a.val * g.val * a.val⁻¹ := rfl
      rw [jordanRegular,hr]
      constructor
      · intro h
        apply hg.1
        simpa [mul_assoc] using congrArg (fun z => a.val⁻¹ * z * a.val) h
      · intro h
        apply hg.2
        simpa [mul_assoc] using congrArg (fun z => a.val⁻¹ * z * a.val) h
    · rw [hK]
      ext x
      rw [Subgroup.mem_map,Subgroup.mem_centralizer_singleton_iff]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact (Subgroup.mem_centralizer_singleton_iff.mp hy).map e
      · intro hx
        exact ⟨e.symm x,Subgroup.mem_centralizer_singleton_iff.mpr
          (by simpa using hx.map e.symm),e.apply_symm_apply _⟩⟩

-- 共役による極大可換部分群への群作用を定める。
instance jordanAction : MulAction G (JordanParts G) where
  smul := jordanConj G
  one_smul K := by
    apply Subtype.ext
    change K.val.map (MulAut.conj (1 : G)).toMonoidHom = K.val
    rw [map_one]; exact Subgroup.map_id K.val
  mul_smul a b K := by
    apply Subtype.ext
    change K.val.map (MulAut.conj (a*b)).toMonoidHom =
      (K.val.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom
    rw [map_mul,Subgroup.map_map]
    rfl

-- 極大可換部分群を共役でまとめた軌道の集合を表す。
abbrev JordanClasses := orbitRel.Quotient G (JordanParts G)

-- 共役で移り合う極大可換部分群は同じ位数を持つ。
omit [Finite G] in
theorem jordan_conjugate_card (a : G) (K : JordanParts G) :
    Nat.card (a • K).val = Nat.card K.val :=
  Subgroup.card_map_of_injective (f := (MulAut.conj a).toMonoidHom) (MulAut.conj a).injective

-- 共役作用での部分群の安定化群はその正規化群に等しい。
omit [Finite G] in
theorem jordan_stabilizer (K : JordanParts G) :
    stabilizer G K = Subgroup.normalizer (K.val : Set G) := by
  ext a
  rw [mem_stabilizer_iff,Subtype.ext_iff,Subgroup.mem_normalizer_iff_map_conj_eq]
  rfl

omit [Finite G] in
/-- 各共役類の大きさは正規化群の指数。 -/
theorem jordan_orbit_card (K : JordanParts G) :
    Nat.card (orbit G K) * Nat.card (Subgroup.normalizer (K.val : Set G)) = Nat.card G := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer G K),jordan_stabilizer]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

/-- 単位四元数の共役で実部は不変。可換な共役元は自分自身か逆元に限る。 -/
theorem jordan_unit_conj (q x : U) (hc : Commute (q*x*q⁻¹) x) :
    q*x*q⁻¹ = x ∨ q*x*q⁻¹ = x⁻¹ := by
  let y := q*x*q⁻¹
  have hr : y.val.re = x.val.re := by
    have rot (a b : ℍ[ℝ]) : (a*b).re = (b*a).re := by simp; ring
    change ((q.val*x.val)*star q.val).re = _
    rw [rot,← mul_assoc,Quaternion.star_mul_self,unitQuaternion_normSq,Quaternion.coe_one,one_mul]
  have he : y.val + star y.val = x.val + star x.val := by
    rw [Quaternion.self_add_star',Quaternion.self_add_star',hr]
  have hxy : y.val * x.val = x.val * y.val := congrArg (fun a : U => a.val) hc.eq
  have h : (y.val - x.val)*(y.val - star x.val) = 0 := by
    have ht : y.val*y.val + 1 = y.val*x.val + y.val*star x.val := by
      have hh := congrArg (fun a => y.val*a) he
      simpa only [mul_add, Quaternion.self_mul_star,unitQuaternion_normSq,Quaternion.coe_one] using hh
    rw [sub_mul,mul_sub,mul_sub,Quaternion.self_mul_star,unitQuaternion_normSq,
      Quaternion.coe_one,← hxy]
    rw [show y.val*y.val = y.val*x.val + y.val*star x.val - 1 from eq_sub_of_add_eq ht]
    abel
  rcases mul_eq_zero.mp h with h | h
  · exact .inl (Subtype.ext (sub_eq_zero.mp h))
  · exact .inr (Subtype.ext (sub_eq_zero.mp h))

-- ある元がその共役と可換なら、その共役は元自身か逆元である。
theorem jordan_conj_or_inv (a x : G) (hc : Commute (a*x*a⁻¹) x) :
    a*x*a⁻¹ = x ∨ a*x*a⁻¹ = x⁻¹ := by
  obtain ⟨_,f,hf,_⟩ := unitarize G
  let e := fSU.comp f
  have hi : Function.Injective e := SU2_equiv_U.injective.comp hf
  have h := hc.map e
  rw [map_mul,map_mul,map_inv] at h
  have ht := jordan_unit_conj _ _ h
  rcases ht with ht | ht
  · left; apply hi; simpa only [map_mul,map_inv] using ht
  · right; apply hi; simpa only [map_mul,map_inv] using ht


/-- 正規化群が K を真に含む場合、K 以外の剰余類は一つだけ。 -/
theorem jordan_normalizer (K : JordanParts G) :
    Subgroup.normalizer (K.val : Set G) = K.val ∨
    Nat.card (Subgroup.normalizer (K.val : Set G)) = 2 * Nat.card K.val := by
  let N := Subgroup.normalizer (K.val : Set G)
  have hle : K.val ≤ N := Subgroup.le_normalizer
  by_cases h : N ≤ K.val
  · exact .inl (le_antisymm h hle)
  obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp h
  obtain ⟨x,_,he⟩ := K.property
  have hx : x ∈ K.val := by rw [he]; exact Subgroup.mem_centralizer_singleton_iff.mpr (.refl _)
  have hi (g : G) (hg : g ∈ N) (hng : g ∉ K.val) : g*x*g⁻¹ = x⁻¹ := by
    have hc := jordan_abelian G K _ x ((Subgroup.mem_normalizer_iff.mp hg x).mp hx) hx
    refine (jordan_conj_or_inv G g x hc).resolve_left (fun h => hng ?_)
    rw [he,Subgroup.mem_centralizer_singleton_iff]
    exact mul_inv_eq_iff_eq_mul.mp h
  have hu : (N : Set G) = (K.val : Set G) ∪ (a * ·) '' (K.val : Set G) := by
    ext g
    constructor
    · intro hg
      by_cases hk : g ∈ K.val
      · exact .inl hk
      right
      refine ⟨a⁻¹*g,?_,mul_inv_cancel_left _ _⟩
      change a⁻¹*g ∈ K.val
      rw [he,Subgroup.mem_centralizer_singleton_iff]
      have ht := (hi g hg hk).trans (hi a ha ha').symm
      exact (show a⁻¹*g*x = x*(a⁻¹*g) by
        simpa [mul_assoc] using congrArg (fun z => a⁻¹*z*g) ht)
    · rintro (hk | ⟨y,hy,rfl⟩)
      · exact hle hk
      · exact N.mul_mem ha (hle hy)
  have hd : Disjoint (K.val : Set G) ((a * ·) '' (K.val : Set G)) := by
    rw [Set.disjoint_left]
    rintro _ hk ⟨y,hy,rfl⟩
    exact ha' ((K.val.mul_mem_cancel_right hy).mp hk)
  right
  change Nat.card N = _
  change (N : Set G).ncard = _
  rw [hu,Set.ncard_union_eq hd,
    Set.ncard_image_of_injective _ (mul_right_injective a),two_mul]
  rfl

/-- 各共役類から代表を一つ取り、その正規化群の位数で割る。 -/
theorem jordan_step4 [Fintype (JordanClasses G)] :
    Nat.card G = jordanZ G + ∑ i : JordanClasses G,
      Nat.card G / Nat.card (Subgroup.normalizer (i.out.val : Set G)) *
        (Nat.card i.out.val - jordanZ G) := by
  classical
  let _ := Fintype.ofFinite (JordanParts G)
  let _ (i : JordanClasses G) := Fintype.ofFinite (orbit G i.out)
  have h := jordan_step3 G
  conv_lhs => rw [h]
  congr 1
  rw [← Equiv.sum_comp (selfEquivSigmaOrbits G (JordanParts G)).symm
    (fun K : JordanParts G => Nat.card K.val - jordanZ G),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have hm := jordan_orbit_card G i.out
  have hd : Nat.card G / Nat.card (Subgroup.normalizer (i.out.val : Set G)) =
      Nat.card (orbit G i.out) := by
    rw [← hm,Nat.mul_div_cancel _ Nat.card_pos]
  rw [hd,Nat.card_eq_fintype_card,← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro z _
  change Nat.card z.val.val - jordanZ G = _
  obtain ⟨a,ha⟩ := z.property
  change a • i.out = z.val at ha
  rw [← ha,jordan_conjugate_card]

/-- 有理数での Jordan の方程式。各項の分母は |K| または 2|K|。 -/
theorem jordan_equation [Fintype (JordanClasses G)] :
    (1 : ℚ) = (jordanZ G : ℚ) / Nat.card G + ∑ i : JordanClasses G,
      ((Nat.card i.out.val - jordanZ G : ℕ) : ℚ) /
        Nat.card (Subgroup.normalizer (i.out.val : Set G)) := by
  have hn : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  apply (mul_right_cancel₀ hn)
  rw [one_mul,add_mul,div_mul_cancel₀ _ hn,Finset.sum_mul]
  have he := congrArg (Nat.cast : ℕ → ℚ) (jordan_step4 G)
  rw [Nat.cast_add,Nat.cast_sum] at he
  refine he.trans (congrArg (_ + ·) ?_)
  apply Finset.sum_congr rfl
  intro i _
  let N := Subgroup.normalizer (i.out.val : Set G)
  have hp : (Nat.card N : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have ho := jordan_orbit_card G i.out
  rw [← ho,Nat.mul_div_cancel _ Nat.card_pos,Nat.cast_mul,Nat.cast_mul]
  change _ = _ / (Nat.card N : ℚ) * (_ * (Nat.card N : ℚ))
  field_simp


omit [Finite G] in
/-- −I₂ を含むときだけ、各部分群から二元を除いて数える。 -/
theorem jordan_scalar_count :
    ((-1 : JordanSL) ∈ G ∧ jordanZ G = 2) ∨
    ((-1 : JordanSL) ∉ G ∧ jordanZ G = 1) := by
  have hs (x : G) : ¬jordanRegular x.val ↔ x.val = 1 ∨ x.val = -1 := by
    unfold jordanRegular
    tauto
  by_cases h : (-1 : JordanSL) ∈ G
  · refine Or.inl ⟨h,?_⟩
    let a : G := ⟨-1,h⟩
    have he : {x : G | ¬jordanRegular x.val} = ({1,a} : Set G) := by
      ext x
      simp only [Set.mem_ofPred_eq,hs,Set.mem_insert_iff,Set.mem_singleton_iff,
        Subtype.ext_iff]
      rfl
    change ({x : G | ¬jordanRegular x.val} : Set G).ncard = 2
    rw [he]
    apply Set.ncard_pair
    intro ha
    have hm : (1 : JordanSL) = -1 := congrArg Subtype.val ha
    have := congrArg (fun m : JordanSL => m.val 0 0) hm
    norm_num at this
  · refine Or.inr ⟨h,?_⟩
    have he : {x : G | ¬jordanRegular x.val} = ({1} : Set G) := by
      ext x
      have hn : x.val ≠ -1 := fun hx => h (hx ▸ x.property)
      simp only [Set.mem_ofPred_eq,hs,hn,or_false,Set.mem_singleton_iff,Subtype.ext_iff]
      rfl
    change ({x : G | ¬jordanRegular x.val} : Set G).ncard = 1
    rw [he,Set.ncard_singleton]

/-- 節末の分類の数値的帰結。§2.2 の回転群への帰着と軌道の分類を使う。
巡回型、二項二面体型、二項正多面体の三つの例外型に対応する。 -/
theorem jordan_orders :
    IsCyclic G ∨ (∃ n : ℕ, 2 ≤ n ∧ Nat.card G = 4*n) ∨
      Nat.card G = 24 ∨ Nat.card G = 48 ∨ Nat.card G = 120 := by
  obtain ⟨_,H,_,_,_,hc⟩ := construction G
  rcases hc with hc | ⟨_,hn,e,hs⟩
  · exact .inl hc
  rcases hs with ⟨_,⟨_,h,hc⟩ | ⟨_,hs⟩⟩
  · exact .inr (.inl ⟨_,h,by rw [hn,hc]; omega⟩)
  · right; right
    rcases hs with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> rw [hn,h] <;> norm_num

end
