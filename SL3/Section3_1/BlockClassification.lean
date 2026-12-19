import SL2.Theorem3.Classification
import SL3.Section3_1.BlockOrders

/-! §3.1.2 p.35　有限部分群の行列式による巡回拡大と、列挙の適用範囲。 -/
open Matrix MatrixGroups Subgroup
noncomputable section

-- 行列式の像は有限巡回群。生成元の持ち上げを核に加えると全体を得る。
theorem sl3GL2Extension (H : Subgroup SL3BlockGL) [Finite H] :
    ∃ K : Subgroup SL(2, ℂ), Finite K ∧
      K.map sl3Lift2 = GeneralLinearGroup.det.ker ⊓ H ∧
      ∃ x ∈ H, H.map GeneralLinearGroup.det = zpowers (GeneralLinearGroup.det x) ∧
        H = K.map sl3Lift2 ⊔ zpowers x ∧
        Nat.card H = orderOf (GeneralLinearGroup.det x) * Nat.card K := by
  let d : SL3BlockGL →* ℂˣ := GeneralLinearGroup.det
  let D := H.map d
  have : Finite D := Finite.of_surjective (fun h : H => (⟨d h,mem_map_of_mem d h.property⟩ : D))
    (by rintro ⟨_,a,ha,rfl⟩; exact ⟨⟨a,ha⟩,rfl⟩)
  have cyc : IsCyclic D := isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp D.subtype)
    (Units.val_injective.comp D.subtype_injective)
  obtain ⟨z,hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq D).mp cyc
  obtain ⟨x,hx,rfl⟩ := (show z ∈ D by rw [← hz]; exact mem_zpowers _)
  let K := H.comap sl3Lift2
  have fk : Finite K := Finite.of_injective (fun k : K => (⟨sl3Lift2 k,k.property⟩ : H))
    (fun _ _ e => Subtype.ext (SpecialLinearGroup.toGL_injective (congrArg Subtype.val e)))
  have eq : K.map sl3Lift2 = d.ker ⊓ H := by
    rw [show K = H.comap sl3Lift2 from rfl,map_comap_eq,sl3Lift2,SpecialLinearGroup.range_toGL_eq_ker_det]
  have gen : H = K.map sl3Lift2 ⊔ zpowers x := by
    rw [eq]
    refine le_antisymm ?_ (sup_le inf_le_right (zpowers_le.mpr hx))
    intro y hy
    have hy' : d y ∈ zpowers (d x) := by rw [hz]; exact mem_map_of_mem d hy
    obtain ⟨k,hk⟩ := hy'
    have u : y * (x^k)⁻¹ ∈ d.ker ⊓ H := by
      refine ⟨MonoidHom.mem_ker.mpr ?_,H.mul_mem hy (H.inv_mem (H.zpow_mem hx k))⟩
      change d x ^ k = d y at hk
      rw [map_mul,map_inv,map_zpow,hk,mul_inv_cancel]
    simpa using (d.ker ⊓ H ⊔ zpowers x).mul_mem (mem_sup_left u)
      (mem_sup_right (show x^k ∈ zpowers x from ⟨k,rfl⟩))
  refine ⟨K,fk,eq,x,hx,hz.symm,gen,?_⟩
  rw [← Subgroup.card_map_of_injective (K := K) (f := sl3Lift2) SpecialLinearGroup.toGL_injective]
  apply sl3DetExtension d gen _ _ _ rfl
  · rw [eq,mem_normalizer_iff]
    intro y
    simp only [mem_inf,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one, mul_eq_left,
      H.mul_mem_cancel_left hx,H.mul_mem_cancel_right (H.inv_mem hx)]
  · rw [eq]
    exact ⟨MonoidHom.mem_ker.mpr (by rw [map_pow]; exact pow_orderOf_eq_one _),H.pow_mem hx _⟩
  · rw [eq]; exact fun h => h.1


-- 第2章の定理3により、核は共役を除いて次の5系列に限られる。
theorem sl3BlockKernelClassification {G : Subgroup SL3C} (hb : sl3TypeB G) :
    ∃ (K : Subgroup SL(2, ℂ)) (x : SL3BlockGL) (P : SL(2, ℂ)),
      G = (K.map sl3Lift2 ⊔ zpowers x).map sl3Embed ∧
      Nat.card G = orderOf (GeneralLinearGroup.det x) * Nat.card K ∧
      (let L := K.map (MulAut.conj P).toMonoidHom
       (∃ n, 1 ≤ n ∧ L = cyclicSubgroup n) ∨ (∃ n, 2 ≤ n ∧ L = BD4n_subgroup n) ∨
        L = BT24_subgroup ∨ L = BO48_subgroup ∨ L = BI120_subgroup) := by
  obtain ⟨H,hH,rfl⟩ := hb
  obtain ⟨K,hK,_,x,_,_,e,c⟩ := sl3GL2Extension H
  obtain ⟨P,hP⟩ := theorem_3 K
  exact ⟨K,x,P,congrArg (Subgroup.map sl3Embed) e,
    (Subgroup.card_map_of_injective sl3Embed_injective).trans c,hP⟩

-- 位数3の対角行列と、それを逆元に移す位数2の行列による例。
set_option maxHeartbeats 600000 in
theorem sl3BlockSix :
    ∃ H : Subgroup SL3BlockGL, Nat.card H = 6 ∧
      ∃ a ∈ H, ∃ b ∈ H, b*a ≠ a*b := by
  let a := sl3Lift2 ((A 3)^2)
  let b := sl3Lift2 j * sl3Scalar2 4
  have o : orderOf a = 3 := by
    unfold a
    rw [orderOf_injective sl3Lift2 SpecialLinearGroup.toGL_injective,
      orderOf_pow' _ (by decide : 2 ≠ 0),A,orderOf_M _ (by decide)]
    decide
  have flip : b*a*b⁻¹ = a⁻¹ := by
    have e : j*(A 3)^2 = ((A 3)^2)⁻¹*j := by simpa using h₁ 3 2
    have s : sl3Scalar2 4 * a = a * sl3Scalar2 4 := GeneralLinearGroup.scalar_commute _ _
    unfold b
    rw [mul_assoc (sl3Lift2 j) (sl3Scalar2 4) a,s,← mul_assoc (sl3Lift2 j) a,show sl3Lift2 j * a = a⁻¹ * sl3Lift2 j by
      unfold a; rw [← map_mul,e,map_mul,map_inv],mul_assoc a⁻¹,mul_inv_cancel_right]
  have square : b^2 = 1 := by
    have s : Commute (sl3Scalar2 4) (sl3Lift2 j) := GeneralLinearGroup.scalar_commute _ _
    unfold b
    rw [s.symm.mul_pow,← map_pow,show sl3Scalar2 4 ^ 2 = _ from sl3ScalarHalf (p:=2) (by decide),
      sq,j_sq,← map_mul,neg_mul_neg,one_mul,map_one]
  refine ⟨zpowers a ⊔ zpowers b,?_,a,mem_sup_left (mem_zpowers _),b,
    mem_sup_right (mem_zpowers _),?_⟩
  · rw [show 6 = 2*Nat.card (zpowers a) by rw [Nat.card_zpowers,o]]
    apply sl3DetExtension GeneralLinearGroup.det rfl
    · rw [mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
      change zpowers (b*a*b⁻¹) = _
      rw [flip,zpowers_inv]
    · rw [square]; exact one_mem _
    · rintro _ ⟨k,rfl⟩
      rw [map_zpow,sl3LiftDet, _root_.one_zpow]
    · rw [show b = sl3Lift2 j * sl3Scalar2 4 from rfl,map_mul,sl3LiftDet,one_mul]
      exact sl3ScalarDetOrder (p:=2) (by decide)
  · intro e
    rw [e,mul_inv_cancel_right] at flip
    have d := orderOf_dvd_of_pow_eq_one (show a^2 = 1 by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr flip)
    rw [o] at d
    contradiction

-- 4系列を全ての有限 GL(2,ℂ) 部分群のリストと解釈すると、位数6の例が漏れる。
theorem sl3BlockListCounterexample :
    ∃ G : Subgroup SL3C, Finite G ∧ sl3TypeB G ∧ Nat.card G = 6 ∧
      ¬ sl3UpToBasis G (fun L => sl3TypeA L ∨ ∃ f, L = sl3BlockGroup f) := by
  obtain ⟨H,c,a,ha,b,hb,ne⟩ := sl3BlockSix
  have fh := sl3FiniteCard c (by decide)
  have g : Nat.card (H.map sl3Embed) = 6 :=
    (Subgroup.card_map_of_injective sl3Embed_injective).trans c
  refine ⟨_,sl3FiniteCard g (by decide),⟨H,fh,rfl⟩,g,?_⟩
  rintro ⟨P,h|⟨f,e⟩⟩
  · let t := (MulAut.conj P).toMonoidHom.comp sl3Embed
    have mem (x) (hx : x ∈ H) : t x ∈ sl3Conjugate (H.map sl3Embed) P :=
      mem_map_of_mem _ (mem_map_of_mem _ hx)
    have u := sl3TypeA_abelian h _ (mem b hb) _ (mem a ha)
    rw [← map_mul,← map_mul] at u
    exact ne (((MulAut.conj P).injective.comp sl3Embed_injective) u)
  · have d := (sl3BlockSize f).2
    rw [← e,sl3Conjugate,Subgroup.card_map_of_injective (MulAut.conj P).injective,g] at d
    contradiction

end
