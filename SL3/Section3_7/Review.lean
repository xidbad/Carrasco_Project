import SL3.Section3_5.Valentiner
import SL3.Section3_7.Classification

/-! pp.52–53. §3.7 の正規部分群による場合分けには順序が必要である。 -/
open Matrix Module Subgroup
noncomputable section

-- 中心元 Z の作用は各座標を ω 倍する。
theorem sl3Z_action (v : Vec3C) : sl3Z.val *ᵥ v = sl3Omega • v := by
  ext i
  fin_cases i <;> simp [sl3Z,mulVec,dotProduct,Fin.sum_univ_succ]

-- E によって保たれる1次元部分空間は存在しない。
theorem sl3NoStableLine (W : Submodule ℂ Vec3C) (h : sl3Stable sl3E W)
    (dim : finrank ℂ W = 1) : False := by
  obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show W ≠ ⊥ by intro e; rw [Submodule.finrank_eq_zero.mpr e] at dim; contradiction)
  have ev (g : SL3C) (m : g ∈ sl3E) : ∃ a : ℂ, g.val *ᵥ v = a • v := by
    let u : W := ⟨v,hv⟩
    have un : u ≠ 0 := fun e => ne (congrArg Subtype.val e)
    have mem : (⟨_,h g m v hv⟩ : W) ∈ Submodule.span ℂ {u} := by
      rw [(finrank_eq_one_iff_of_ne_zero u un).mp dim]; trivial
    obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp mem
    exact ⟨a,congrArg Subtype.val e.symm⟩
  obtain ⟨a,ha⟩ := ev sl3T (subset_closure (by simp))
  obtain ⟨b,hb⟩ := ev sl3S (subset_closure (by simp))
  have e : (sl3T*sl3S).val *ᵥ v = (sl3S*sl3T).val *ᵥ v := by
    rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,← mulVec_mulVec,
      ← mulVec_mulVec,ha,hb,mulVec_smul,mulVec_smul,ha,hb,smul_comm]
  let g := sl3S*sl3T
  have nz : g.val *ᵥ v ≠ 0 := by
    intro eq
    have hh := congrArg (fun w => (g⁻¹).val *ᵥ w) eq
    rw [mulVec_mulVec,← SpecialLinearGroup.coe_mul,inv_mul_cancel] at hh
    exact ne (by simpa using hh)
  rw [sl3RelTS,mul_assoc,SpecialLinearGroup.coe_mul,← mulVec_mulVec,sl3Z_action] at e
  have hn : sl3Omega ≠ 1 := (Complex.isPrimitiveRoot_exp 3 (by decide)).ne_one (by decide)
  exact hn (smul_left_injective ℂ nz (e.trans (one_smul ℂ _).symm))

-- E が既約であることを示す。
theorem sl3E_irreducible : ¬ sl3Reducible sl3E := by
  have := sl3FiniteCard sl3E_card (by decide)
  rintro ⟨W,hb,ht,hw⟩
  obtain ⟨U,hc,hu⟩ := sl3InvariantComplement sl3E W hw
  have a : finrank ℂ W ≠ 0 := mt Submodule.finrank_eq_zero.mp hb
  have b : finrank ℂ U ≠ 0 := by
    intro e
    have u := hc.sup_eq_top
    rw [Submodule.finrank_eq_zero.mp e,sup_bot_eq] at u
    exact ht u
  have dim := Submodule.finrank_add_eq_of_isCompl hc
  rw [show finrank ℂ Vec3C = 3 by simp [Vec3C]] at dim
  by_cases m : finrank ℂ W = 1
  · exact sl3NoStableLine W hw m
  exact sl3NoStableLine U hu (by omega)

-- E が原始群であることを示す。
theorem sl3E_primitive : sl3Primitive sl3E := by
  refine ⟨sl3E_irreducible, fun h => ?_⟩
  obtain ⟨b,ρ,hp⟩ := sl3LineAction sl3E h
  obtain ⟨g,hg⟩ := sl3HasCycle ρ (sl3NoFixedLine sl3E_irreducible b ρ hp)
  let v : sl3E := ⟨sl3V,subset_closure (by simp)⟩
  let s : sl3E := ⟨sl3S,subset_closure (by simp)⟩
  let t : sl3E := ⟨sl3T,subset_closure (by simp)⟩
  have h4 : ρ v ^ 4 = 1 := by
    rw [← map_pow,show v^4 = 1 from Subtype.ext
      (show sl3V^4 = 1 by rw [show 4 = 2*2 by decide,pow_mul,sl3V_sq,sl3RelQ2]),map_one]
  have h2 : ρ v ^ 2 = 1 := by
    rcases sl3SixPermutations (ρ v) with e|e|e|e|e|e <;> rw [e] at h4 ⊢ <;>
      first | decide | exact ((by decide : ¬ _ ) h4).elim
  have hs : ρ s = 1 := by
    have e : v^2*s = s^2*v^2 := Subtype.ext (show sl3V^2*sl3S = sl3S^2*sl3V^2 by
      rw [sl3V_sq,sl3RelQS])
    have u := congrArg ρ e
    rw [map_mul,map_mul,map_pow,h2,one_mul,mul_one,map_pow,sq] at u
    exact mul_right_cancel (u.symm.trans (one_mul _).symm)
  have ht : ρ t = 1 := by
    have u := congrArg ρ (show v*s = t*v from Subtype.ext sl3RelVS)
    rw [map_mul,map_mul,hs,mul_one] at u
    exact mul_right_cancel (u.symm.trans (one_mul _).symm)
  let N := (zpowers (ρ v)).comap ρ
  have le : sl3E ≤ N.map sl3E.subtype := by
    apply (Subgroup.closure_le _).mpr
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨⟨s,show ρ s ∈ zpowers (ρ v) by rw [hs]; exact one_mem _,rfl⟩,
      ⟨t,show ρ t ∈ zpowers (ρ v) by rw [ht]; exact one_mem _,rfl⟩,
      ⟨v,mem_zpowers _,rfl⟩⟩
  obtain ⟨u,hu,eq⟩ := le g.property
  have m : ρ g ∈ zpowers (ρ v) := (show u = g from Subtype.ext eq) ▸ hu
  have bad : ρ g ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_mem_zpowers m).trans (orderOf_dvd_iff_pow_eq_one.mpr h2))
  rw [hg] at bad
  exact (by decide : sl3Tau ^ 2 ≠ 1) bad

-- E は可約な真の非自明正規部分群を持つ。
theorem sl3E_has_reducible_normal : sl3HasNormal sl3E sl3Reducible := by
  have le : sl3Center ≤ sl3E := by
    rw [sl3CenterGen]
    exact zpowers_le.mpr (sl3HessianChain.2.1 (sl3HessianChain.1 sl3Z_mem_C))
  have eq := Subgroup.map_subgroupOf_eq_of_le le
  have card : Nat.card (sl3Center.subgroupOf sl3E) = 3 :=
    (Nat.card_congr (subgroupOfEquivOfLe le).toEquiv).trans sl3Center_card
  have : sl3Center.Normal := by unfold sl3Center; infer_instance
  refine ⟨sl3Center.subgroupOf sl3E,Subgroup.normal_subgroupOf,?_,?_,eq.symm ▸ sl3Center_reducible⟩
  · intro e
    have h := Subgroup.card_eq_one.mpr e
    rw [card] at h; contradiction
  · intro e
    rw [e,Subgroup.card_top,sl3E_card] at card; contradiction

/-- §3.7 の結論にある各例外群の位数は生成元から求めた値に等しい。 -/
theorem sl3ExceptionalOrders (G : Subgroup SL3C) :
    (sl3EFG G → Nat.card G = 108 ∨ Nat.card G = 216 ∨ Nat.card G = 648) ∧
    (sl3HI G → Nat.card G = 60 ∨ Nat.card G = 168) ∧
    (sl3JKL G → Nat.card G = 180 ∨ Nat.card G = 504 ∨ Nat.card G = 1080) := by
  have card (P : SL3C) : Nat.card (sl3Conjugate G P) = Nat.card G :=
    Subgroup.card_map_of_injective (MulAut.conj P).injective
  refine ⟨?_,?_,?_⟩
  · rintro ⟨P,e|e|e⟩ <;> rw [← card P,e] <;> simp [sl3E_card,sl3F_card,sl3G_card]
  · rintro ⟨P,e|e⟩ <;> rw [← card P,e] <;> simp [sl3H_card,sl3I_card]
  · rintro ⟨P,e|e|e⟩ <;> rw [← card P,e] <;> simp [sl3J_card,sl3K_card,sl3L_card]

/-- p.53 の第4項を独立の含意として読むと E が反例となる。
E は原始的で、位数3の可約な正規部分群を持つが、位数108である。 -/
theorem sl3ReviewCounterexample :
    Finite sl3E ∧ sl3Primitive sl3E ∧ sl3HasNormal sl3E sl3Reducible ∧ ¬ sl3JKL sl3E := by
  refine ⟨sl3FiniteCard sl3E_card (by decide),sl3E_primitive,sl3E_has_reducible_normal,?_⟩
  intro h
  have bad := (sl3ExceptionalOrders sl3E).2.2 h
  rw [sl3E_card] at bad
  omega

end
