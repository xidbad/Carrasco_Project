import SL2.Section2_7.Representations

/-! # §2.7.1　黄金比を使った原典の生成元との対応 -/

open MatrixGroups Matrix Complex SpecialLinearGroup Equiv Quaternion

noncomputable section

/-- §2.7.1　原典 p. 29 の黄金比を使った生成元。 -/
def BI120_φ : ℝ := (1 + Real.sqrt 5)/2

-- 黄金比 φ が φ² = φ + 1 を満たすことを示す。
lemma gold_sq : BI120_φ^2 = BI120_φ+1 := by
  unfold BI120_φ
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

-- 黄金比の逆数は φ − 1 である。
lemma gold_inv : BI120_φ⁻¹ = BI120_φ-1 := by
  apply inv_eq_of_mul_eq_one_right
  nlinarith [gold_sq]

-- 黄金比とその逆数を成分に使う単位四元数 T を定める。
def BI120_T : U := ⟨⟨BI120_φ/2,BI120_φ⁻¹/2,1/2,0⟩,mem_U_of_normSq (by
  rw [Quaternion.normSq_def',gold_inv]
  dsimp
  nlinarith [gold_sq])⟩

/-- Tj = BT² なので、原典の中央の生成元 B も T と j から得られる。 -/
theorem golden_word : BI120_T * fSU J = fSU Bu * BI120_T * BI120_T := by
  apply Subtype.ext
  change BI120_T.val * (fSU J).val = (fSU Bu).val * BI120_T.val * BI120_T.val
  rw [J_quat,quaternion_B]
  apply Quaternion.ext <;> simp [BI120_T,gold_inv] <;> nlinarith [gold_sq]

-- 三乗が 1 で自身は 1 でない単位四元数の実部は −1/2 である。
theorem BI120_cube_re (u : U) (hu : u^3 = 1) (hne : u ≠ 1) :
    u.val.re = -1/2 := by
  let x := u.val
  have h : x*x*x = 1 := congrArg (fun a : U => a.val) (show u*u*u = 1 by
    rw [← sq,← pow_succ,hu])
  have hn : x-1 ≠ 0 := sub_ne_zero.mpr (fun he => hne (Subtype.ext he))
  have hs : x*x+x+1 = 0 := by
    apply mul_right_cancel₀ hn
    rw [zero_mul, mul_sub,mul_one,add_mul,add_mul,one_mul,h]
    abel
  have hm : x * star x = 1 := by
    rw [Quaternion.self_mul_star,show Quaternion.normSq x = 1 from unitQuaternion_normSq u,Quaternion.coe_one]
  have he : x + star x + 1 = 0 := by
    apply mul_left_cancel₀ (show x ≠ 0 by intro hz; rw [hz,zero_mul] at hm; exact zero_ne_one hm)
    rw [mul_zero,mul_add,mul_add,hm,mul_one,add_right_comm,hs]
  have hr := congrArg (fun z : ℍ[ℝ] => z.re) he
  simp only [Quaternion.re_add,Quaternion.re_star,Quaternion.re_one,Quaternion.re_zero] at hr
  change x.re = _
  linarith

-- D と E の四元数表示の成分を取り出し、共役の構成に必要な関係式を示す。
theorem BI120_axis_parameters :
    ∃ d b c : ℝ, (fSU Du).val = (⟨-BI120_φ/2,d,0,0⟩ : ℍ[ℝ]) ∧
      (fSU Eu).val = (⟨0,b,0,c⟩ : ℍ[ℝ]) ∧
      d^2 = ((1-BI120_φ)/2)^2 + 1/4 ∧ b^2+c^2 = 1 ∧ d*b = 1/2 := by
  have ha : (ε 5 ^ 3).re = -BI120_φ/2 := by
    have he : ε 5 ^ 3 = Complex.exp (↑(Real.pi / 5 + Real.pi) * Complex.I) := by
      unfold ε
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [he,Complex.exp_ofReal_mul_I_re,Real.cos_add_pi,Real.cos_pi_div_five,BI120_φ]
    ring
  have hd := quaternion_D
  rw [ha] at hd
  have he := quaternion_E
  have hn := unitQuaternion_coordinate_equation (fSU Du)
  have hm := unitQuaternion_coordinate_equation (fSU Eu)
  rw [hd] at hn
  rw [he] at hm
  dsimp at hn hm
  have hu : (fSU Du * fSU Eu)^3 = 1 := by
    rw [← map_mul,← map_pow,← map_one fSU]
    congr 1
    apply faithful
    rw [map_pow,map_mul,map_one]
    exact DE_cube
  have hne : fSU Du * fSU Eu ≠ 1 := by
    intro hh
    have heq : Du * Eu = 1 := SU2_equiv_U.injective (show fSU (Du * Eu) = fSU 1 by
      rw [map_mul,map_one,hh])
    have h : D*E = 1 := by
      have := congrArg su2ToSL heq
      rw [map_mul,map_one] at this
      exact this
    exact E_outside ((mul_eq_one_iff_inv_eq.mp h) ▸ H.inv_mem D_mem)
  have hr := BI120_cube_re _ hu hne
  change ((fSU Du).val * (fSU Eu).val).re = _ at hr
  rw [hd,he] at hr
  simp at hr
  exact ⟨_,_,_,hd,he,by nlinarith [gold_sq],by nlinarith,by nlinarith⟩

/-- 二つの生成系を結ぶ基底変換。q の長さは共役で相殺される。 -/
theorem BI120_intertwiner :
    ∃ q : ℍ[ℝ], q ≠ 0 ∧ q * (fSU Du).val = -BI120_T.val * q ∧
      q * (fSU Eu).val = -(fSU J).val * q := by
  obtain ⟨d,b,c,hd,he,hn,hm,hb⟩ := BI120_axis_parameters
  let e := (1-BI120_φ)/2
  let l := 2*(e-d)
  let u := 1+l*b
  have hl : (e+d)*l = -1/2 := by unfold l e; nlinarith
  have hl' : l^2+1 = -4*d*l := by unfold l e; nlinarith
  have h0 : u ≠ 0 := by
    have hu : u = 2*e*b := by unfold u l; nlinarith
    have h1 : e ≠ 0 := by
      unfold e
      intro h
      have hφ : BI120_φ = 1 := by linarith
      nlinarith [gold_sq]
    have h2 : b ≠ 0 := by intro h; rw [h,mul_zero] at hb; norm_num at hb
    rw [hu]; exact mul_ne_zero (mul_ne_zero (by norm_num) h1) h2
  have h3 : b + 2*l + l^2*b = 0 := by
    linear_combination b*hl' - 4*l*hb
  have h4 : -u*b-l*c*c = l*u := by
    unfold u
    linear_combination -h3 - l*hm
  refine ⟨⟨c,u,l*u,l*c⟩,fun h => h0 (congrArg (fun z : ℍ[ℝ] => z.imI) h),?_,?_⟩
  · rw [hd]
    have ht : -BI120_T.val = (⟨-BI120_φ/2,e,-1/2,0⟩ : ℍ[ℝ]) := by
      apply Quaternion.ext <;> simp [BI120_T,e,gold_inv] <;> ring
    rw [ht]
    apply Quaternion.ext <;> simp
    · unfold l; ring
    · unfold l; ring
    · linear_combination c*hl
    · linear_combination -u*hl
  · rw [he,J_quat]
    apply Quaternion.ext <;> simp
    · linarith
    · unfold u; linear_combination c*h3
    · unfold u; ring
    · unfold u; linear_combination hm - b*h3

-- 非零四元数による共役を単位四元数群の自己準同型として定める。
def BI120_changeBasis (q : ℍ[ℝ]) (hq : q ≠ 0) : U →* U where
  toFun x := ⟨q*x.val*q⁻¹,mem_U_of_normSq (by
    rw [map_mul,map_mul,unitQuaternion_normSq,Quaternion.normSq_inv,mul_one,
      mul_inv_cancel₀ (Quaternion.normSq_ne_zero.mpr hq)])⟩
  map_one' := by
    apply Subtype.ext
    change q*1*q⁻¹ = 1
    rw [mul_one,mul_inv_cancel₀ hq]
  map_mul' x y := by
    apply Subtype.ext
    change q*(x.val*y.val)*q⁻¹ = q*x.val*q⁻¹*(q*y.val*q⁻¹)
    simp only [mul_assoc, inv_mul_cancel_left₀ hq]

-- J と B の四元数像および黄金比を使う T が生成する群を定める。
def goldenGroup : Subgroup U := Subgroup.closure {fSU J,fSU Bu,BI120_T}

/-- 原典 p. 29 の生成系と p. 28 の行列群との同型を共役で実現する。 -/
theorem golden_iso : Nonempty (BI120_subgroup ≃* goldenGroup) := by
  obtain ⟨q,hq,hd,he⟩ := BI120_intertwiner
  let f := BI120_changeBasis q hq
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (mul_left_cancel₀ hq (mul_right_cancel₀ (inv_ne_zero hq)
      (congrArg (fun z : U => z.val) h)))
  have hD : f (fSU Du) = -BI120_T := by
    apply Subtype.ext
    change q * (fSU Du).val * q⁻¹ = -BI120_T.val
    rw [hd,mul_assoc,mul_inv_cancel₀ hq,mul_one]
  have hE : f (fSU Eu) = -fSU J := by
    apply Subtype.ext
    change q * (fSU Eu).val * q⁻¹ = -(fSU J).val
    rw [he,mul_assoc,mul_inv_cancel₀ hq,mul_one]
  let P := Subgroup.closure ({-BI120_T,-fSU J} : Set U)
  have hj : fSU J * fSU J = -1 := by
    rw [← map_mul,J_sq,fSU_minusI]; rfl
  have neg_closed (L : Subgroup U) (hn : (-1 : U) ∈ L) {z : U} (hz : z ∈ L) : -z ∈ L := by
    simpa using L.mul_mem hn hz
  have hmap : BI120_quaternions.map f = goldenGroup := by
    rw [← BI120_quaternion_image,BI120_two_generators,MonoidHom.map_closure,Set.image_insert_eq,
      Set.image_singleton,MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton,hD,hE]
    have hm : -fSU J ∈ P := Subgroup.subset_closure (by simp)
    have hn : (-1 : U) ∈ P := by simpa [hj] using P.mul_mem hm hm
    have ht : BI120_T ∈ P := by
      simpa using neg_closed P hn (show -BI120_T ∈ P from Subgroup.subset_closure (by simp))
    have hu : fSU J ∈ P := by simpa using neg_closed P hn hm
    have hw : fSU Bu ∈ P := by
      have h := P.mul_mem ht hu
      rw [golden_word,P.mul_mem_cancel_right ht,P.mul_mem_cancel_right ht] at h
      exact h
    have hj' : fSU J ∈ goldenGroup := Subgroup.subset_closure (by simp)
    have hn' : (-1 : U) ∈ goldenGroup := hj ▸ goldenGroup.mul_mem hj' hj'
    apply le_antisymm
    · rw [Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff]
      exact ⟨neg_closed _ hn' (Subgroup.subset_closure (by simp)),neg_closed _ hn' hj'⟩
    · rw [goldenGroup,Subgroup.closure_le,Set.insert_subset_iff,Set.insert_subset_iff,Set.singleton_subset_iff]
      exact ⟨hu,hw,ht⟩
  rw [← hmap]
  exact BI120_quaternion_iso.map (fun e => e.trans (BI120_quaternions.equivMapOfInjective f hf))

end
