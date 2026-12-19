import SL2.Section2_4.Matrices

/-! # §2.4　二項二面体群の二重被覆と四元数表示、二面体群との対応 -/

open MatrixGroups Matrix Complex SpecialLinearGroup QuaternionGroup DihedralGroup

noncomputable section

/-- j² = −I₂ と Aⁿ = −I₂ により、被覆の核を含む。 -/
theorem BD4n_minus : j * j = -1 := by
  apply Subtype.ext
  change j.val * j.val = -1
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [j,Matrix.mul_fin_two]

-- A と j の冪および j による A の共役に関する関係式をまとめる。
theorem BD4n_generators (n : ℕ) (hn : 0 < n) :
    A n ^ (2*n) = 1 ∧ j ^ 2 = A n ^ n ∧ A n ^ n = -1 ∧ j * A n * j⁻¹ = (A n)⁻¹ := by
  refine ⟨?_, by rw [sq,h₂ n hn.ne'], ?_, ?_⟩
  · simpa only [A,orderOf_M _ (show 2*n ≠ 0 by omega)] using pow_orderOf_eq_one (M (2*n))
  · rw [← h₂ n hn.ne',BD4n_minus]
  · simpa [mul_assoc] using congrArg (fun x => x * j⁻¹) (h₁ n 1)

-- 逆行列と共役転置が一致する特殊線形行列は SU(2) に属する。
theorem BD4n_unitary_of_inv (g : SL(2, ℂ)) (h : g⁻¹.val = star g.val) :
    g.val ∈ SU 2 := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_,g.property⟩
  rw [← h,← SpecialLinearGroup.coe_mul,mul_inv_cancel,SpecialLinearGroup.coe_one]

-- 対角生成元 A を SU(2) の元として定める。
def BD4n_R (n : ℕ) : SU 2 := ⟨(A n).val, BD4n_unitary_of_inv _ (by
  have h : (starRingEnd ℂ) (ε (2*n)) = (ε (2*n))⁻¹ := by
    unfold ε
    rw [← Complex.exp_conj,← Complex.exp_neg]
    simp [map_ofNat,neg_div]
  rw [SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [A,M,Matrix.star_apply,h])⟩

-- 生成行列 j を SU(2) の元として定める。
def BD4n_S : SU 2 := ⟨j.val, BD4n_unitary_of_inv _ (by
  rw [SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [j,Matrix.star_apply])⟩

-- A と j の持ち上げが生成する SU(2) の部分群を定める。
def BD4n_binary (n : ℕ) : Subgroup (SU 2) := Subgroup.closure {BD4n_R n,BD4n_S}

-- SU(2) で定義した二項二面体群の行列像は標準部分群 BD₄ₙ に等しい。
theorem BD4n_matrices (n : ℕ) : (BD4n_binary n).map su2ToSL = BD4n_subgroup n := by
  rw [BD4n_binary,MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]
  rfl

-- SU(2) の行列表示が忠実であることを示す。
theorem BD4n_faithful : Function.Injective su2ToSL :=
  fun _ _ h => Subtype.ext (congrArg (fun a : SL(2, ℂ) => a.val) h)

-- 正の n に対し SU(2) 内の二項二面体群の位数は 4n である。
theorem BD4n_cardinality (n : ℕ) (hn : 0 < n) : Nat.card (BD4n_binary n) = 4*n := by
  rw [← Subgroup.card_map_of_injective (K := BD4n_binary n) BD4n_faithful,BD4n_matrices]
  exact binary_dihedral_order n hn

/-- 定理15の被覆を制限すると位数 2n の回転群を得る。 -/
theorem BD4n_projection (n : ℕ) (hn : 0 < n) (π : SU 2 →* SO 3) (hk : π.ker = plusminusI) :
    Nat.card ((BD4n_binary n).map π) = 2*n ∧ ((BD4n_binary n).map π).comap π = BD4n_binary n := by
  have hs : BD4n_S ∈ BD4n_binary n := Subgroup.subset_closure (by simp)
  have hss : BD4n_S * BD4n_S = minusI := BD4n_faithful (by rw [map_mul]; exact BD4n_minus)
  have hl : plusminusI ≤ BD4n_binary n := by
    rw [plusminusI,Subgroup.closure_le,Set.singleton_subset_iff,← hss]
    exact (BD4n_binary n).mul_mem hs hs
  refine ⟨?_,Subgroup.comap_map_eq_self (hk ▸ hl)⟩
  let f := π.subgroupMap (BD4n_binary n)
  have hc : Nat.card f.ker = 2 := by
    rw [show f.ker = plusminusI.subgroupOf (BD4n_binary n) by
      unfold f; rw [Subgroup.ker_subgroupMap,hk],
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hl).toEquiv,
      plusminusI,← Subgroup.zpowers_eq_closure,Nat.card_zpowers]
    apply orderOf_eq_prime (by rw [sq,minusI_mul_minusI])
    intro he
    have hh := congrArg (fun x : SU 2 => x.val 0 0) he
    change (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at hh
    norm_num at hh
  have h := BD4n_cardinality n hn
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,hc,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f
      (π.subgroupMap_surjective (BD4n_binary n))).toEquiv] at h
  omega

/-- §2.4.1　単位四元数 cos(π/n)+i sin(π/n) と j。 -/
theorem quaternion_R (n : ℕ) : (SU2_equiv_U (BD4n_R n)).val =
    (⟨Real.cos (Real.pi/n),Real.sin (Real.pi/n),0,0⟩ : Quaternion ℝ) := by
  have he : ε (2*n) = Complex.exp (↑(Real.pi/n) * I) := by
    unfold ε
    congr 1
    push_cast
    ring
  change SU2_to_U (A n).val = _
  have hr := Complex.exp_ofReal_mul_I_re (Real.pi / n)
  have hi := Complex.exp_ofReal_mul_I_im (Real.pi / n)
  push_cast at hr hi
  simp [SU2_to_U,A,M,he,hr,hi]

-- 第2生成元に対応する四元数は虚数単位 j である。
theorem quaternion_S : (SU2_equiv_U BD4n_S).val = (⟨0,0,1,0⟩ : Quaternion ℝ) := by
  change SU2_to_U j.val = _
  simp [SU2_to_U,j]

-- 二つの生成元を単位四元数に移して生成部分群を定める。
def BD4n_quaternions (n : ℕ) := Subgroup.closure {SU2_equiv_U (BD4n_R n), SU2_equiv_U BD4n_S}

-- 二項二面体群の行列表示と四元数表示は同型である。
theorem BD4n_quaternion_iso (n : ℕ) : Nonempty (BD4n_subgroup n ≃* BD4n_quaternions n) := by
  have h : (BD4n_binary n).map SU2_equiv_U.toMonoidHom = BD4n_quaternions n := by
    rw [BD4n_binary,MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]
    rfl
  rw [← BD4n_matrices n,← h]
  exact ⟨((BD4n_binary n).equivMapOfInjective _ BD4n_faithful).symm.trans
    ((BD4n_binary n).equivMapOfInjective _ SU2_equiv_U.injective)⟩

/-- 指数を 2n で読んだ対角成分。 -/
def BD4n_power (n : ℕ) (k : ZMod (2*n)) : SL(2, ℂ) := A n ^ k.val

-- 指数を 2n を法として加える操作は対角生成元の冪の積に対応する。
theorem BD4n_add_power {n : ℕ} [NeZero n] (s t : ZMod (2*n)) :
    BD4n_power n (s+t) = BD4n_power n s * BD4n_power n t := by
  have hn := NeZero.pos n
  rw [BD4n_power,ZMod.val_add,← pow_eq_pow_mod _ (BD4n_generators n hn).1,pow_add]
  rfl

-- 対角生成元の冪を j の右に移すと指数の符号が反転する。
theorem BD4n_move_j {n : ℕ} [NeZero n] (s t : ZMod (2*n)) :
    BD4n_power n s * (j * BD4n_power n t) = j * BD4n_power n (t-s) := by
  have h : j * BD4n_power n s = (BD4n_power n s)⁻¹ * j := by
    have hh := h₁ n (s.val : ℤ)
    rw [zpow_neg,zpow_natCast] at hh
    exact hh
  have he : BD4n_power n s * j * BD4n_power n s = j := by
    rw [mul_assoc,h,mul_inv_cancel_left]
  rw [← mul_assoc]
  calc
    _ = BD4n_power n s * j * (BD4n_power n s * BD4n_power n (t-s)) := by
      rw [← BD4n_add_power,add_comm s,sub_add_cancel]
    _ = _ := by rw [← mul_assoc,he]

/-- mathlib の QuaternionGroup n の aᵏ と xaᵏ を Aᵏ と jAᵏ に送る。 -/
def BD4n_representation (n : ℕ) [NeZero n] : QuaternionGroup n →* SL(2, ℂ) where
  toFun
    | .a k => BD4n_power n k
    | .xa k => j * BD4n_power n k
  map_one' := by rw [QuaternionGroup.one_def]; simp [BD4n_power]
  map_mul' g h := by
    cases g with
    | a s =>
      cases h with
      | a t => exact BD4n_add_power s t
      | xa t => exact (BD4n_move_j s t).symm
    | xa s =>
      cases h with
      | a t => exact (congrArg (j * ·) (BD4n_add_power s t)).trans (mul_assoc _ _ _).symm
      | xa t =>
        change BD4n_power n (↑n + t - s) = j * BD4n_power n s * (j * BD4n_power n t)
        have hn : j*j = BD4n_power n n := by
          rw [BD4n_power,ZMod.val_natCast,← pow_eq_pow_mod _ (BD4n_generators n (NeZero.pos n)).1]
          exact h₂ n (NeZero.ne n)
        rw [mul_assoc,BD4n_move_j,← mul_assoc,hn,← BD4n_add_power,add_sub_assoc]

-- 一般化四元数群からの表現の像が BD₄ₙ 全体であることを示す。
theorem BD4n_representation_range (n : ℕ) [NeZero n] :
    (BD4n_representation n).range = BD4n_subgroup n := by
  apply le_antisymm
  · have ha : A n ∈ BD4n_subgroup n := Subgroup.subset_closure (by simp)
    have hj : j ∈ BD4n_subgroup n := Subgroup.subset_closure (by simp)
    rintro _ ⟨g,rfl⟩
    cases g with
    | a k => exact (BD4n_subgroup n).pow_mem ha k.val
    | xa k => exact (BD4n_subgroup n).mul_mem hj ((BD4n_subgroup n).pow_mem ha k.val)
  · rw [BD4n_subgroup,Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    refine ⟨⟨a (↑(1:ℕ)),?_⟩,⟨xa 0,?_⟩⟩
    · change BD4n_power n ↑(1:ℕ) = _
      rw [BD4n_power,ZMod.val_natCast,← pow_eq_pow_mod _ (BD4n_generators n (NeZero.pos n)).1,pow_one]
    · change j * BD4n_power n 0 = _
      simp [BD4n_power]

-- 二項二面体群の行列表示と抽象的な一般化四元数群の同型を得る。
theorem dicyclic_iso (n : ℕ) [NeZero n] :
    Nonempty (QuaternionGroup n ≃* BD4n_subgroup n) := by
  have hc : Nat.card (BD4n_subgroup n) = 4*n := binary_dihedral_order n (NeZero.pos n)
  rw [← BD4n_representation_range n] at hc ⊢
  refine ⟨MulEquiv.ofBijective (BD4n_representation n).rangeRestrict
    ((Nat.bijective_iff_surjective_and_card _).mpr ⟨(BD4n_representation n).rangeRestrict_surjective,?_⟩)⟩
  rw [hc,Nat.card_eq_fintype_card,QuaternionGroup.card]

/-- 被覆 π による回転群。r k は主軸の回転、sr k はそれに垂直な軸の半回転。 -/
theorem BD4n_rotation_iso (n : ℕ) [NeZero n] (π : SU 2 →* SO 3) (hk : π.ker = plusminusI) :
    Nonempty (DihedralGroup n ≃* (BD4n_binary n).map π) := by
  have hn := NeZero.pos n
  have hm : π minusI = 1 := by
    rw [← MonoidHom.mem_ker,hk,plusminusI]
    exact Subgroup.subset_closure rfl
  have hs : π BD4n_S * π BD4n_S = 1 := by
    rw [← map_mul,show BD4n_S*BD4n_S = minusI from BD4n_faithful (by rw [map_mul]; exact BD4n_minus),hm]
  have hr : π (BD4n_R n)^n = 1 := by
    rw [← map_pow,show BD4n_R n ^ n = minusI from BD4n_faithful (by rw [map_pow]; exact (BD4n_generators n hn).2.2.1),hm]
  let f (k : ZMod n) := π (BD4n_R n)^k.val
  have hadd (k l : ZMod n) : f (k+l) = f k * f l := by
    unfold f
    rw [ZMod.val_add,← pow_eq_pow_mod _ hr,pow_add]
  have hmove (k l : ZMod n) : f k * (π BD4n_S * f l) = π BD4n_S * f (l-k) := by
    have hc : BD4n_R n ^ k.val * BD4n_S * BD4n_R n ^ k.val = BD4n_S := by
      apply BD4n_faithful
      rw [map_mul,map_mul,map_pow]
      change A n ^ k.val * j * A n ^ k.val = j
      have hh := h₁ n (k.val : ℤ)
      rw [zpow_neg,zpow_natCast] at hh
      rw [mul_assoc,hh,mul_inv_cancel_left]
    have he : f k * π BD4n_S * f k = π BD4n_S := by
      simpa only [map_mul,map_pow] using congrArg π hc
    rw [← mul_assoc]
    calc
      _ = f k * π BD4n_S * (f k * f (l-k)) := by rw [← hadd,add_comm k,sub_add_cancel]
      _ = _ := by rw [← mul_assoc,he]
  let ρ : DihedralGroup n →* SO 3 := {
    toFun := fun g => match g with
      | .r k => f k
      | .sr k => π BD4n_S * f k
    map_one' := by rw [DihedralGroup.one_def]; simp [f]
    map_mul' := by
      rintro (k|k) (l|l)
      · exact hadd k l
      · exact (hmove k l).symm
      · exact (congrArg (π BD4n_S * ·) (hadd k l)).trans (mul_assoc _ _ _).symm
      · change f (l-k) = π BD4n_S * f k * (π BD4n_S * f l)
        rw [mul_assoc,hmove,← mul_assoc,hs,one_mul] }
  have he : (BD4n_binary n).map π = ρ.range := by
    rw [BD4n_binary,MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]
    apply le_antisymm
    · rw [Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff]
      refine ⟨⟨r (↑(1:ℕ)),?_⟩,⟨sr 0,?_⟩⟩
      · change π (BD4n_R n) ^ (↑(1:ℕ) : ZMod n).val = _
        rw [ZMod.val_natCast,← pow_eq_pow_mod _ hr,pow_one]
      · change π BD4n_S * f 0 = _
        simp [f]
    · let L := Subgroup.closure ({π (BD4n_R n),π BD4n_S} : Set (SO 3))
      have hR : π (BD4n_R n) ∈ L := Subgroup.subset_closure (by simp)
      have hS : π BD4n_S ∈ L := Subgroup.subset_closure (by simp)
      rintro _ ⟨g,rfl⟩
      cases g with
      | r k => exact L.pow_mem hR k.val
      | sr k => exact L.mul_mem hS (L.pow_mem hR k.val)
  have ho := (BD4n_projection n hn π hk).1
  rw [he] at ho ⊢
  exact ⟨MulEquiv.ofBijective ρ.rangeRestrict ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨ρ.rangeRestrict_surjective,DihedralGroup.nat_card.trans ho.symm⟩)⟩

end
