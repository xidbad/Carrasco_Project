import SL2.Section2_5.BinaryTetrahedral
import SL2.Section2_6.Matrices

/-! # §2.6　二項八面体群の四元数表示、対称群 S₄ と回転群の対応 -/

open MatrixGroups Matrix Complex SpecialLinearGroup Equiv

noncomputable section

-- 生成行列 C を SU(2) の元として定める。
def Cu : SU 2 := ⟨C.val, unitary_of_entries C (by simp [C,sub_eq_add_neg]) (by simp [C,sub_eq_add_neg])⟩

-- j、B、C の持ち上げが生成する二項八面体群を定める。
def BO48_binary : Subgroup (SU 2) := Subgroup.closure {J, Bu, Cu}

-- 二項八面体群の行列像が標準部分群 BO₄₈ に一致することを示す。
theorem BO48_matrices : BO48_binary.map su2ToSL = BO48_subgroup := by
  rw [BO48_binary,MonoidHom.map_closure]
  simp only [Set.image_insert_eq,Set.image_singleton]
  rfl

-- 二項八面体群の位数は 48 である。
theorem BO48_cardinality : Nat.card BO48_binary = 48 :=
  (matrix_card (BO48_matrices)).trans (binary_octahedral_order)

-- 二項八面体群は生成元 J を含む。
theorem BO48_contains_J : J ∈ BO48_binary := Subgroup.subset_closure (by simp)

-- 二項八面体群の回転像の位数は 24 である。
theorem BO48_rotation_order : Nat.card BO48_binary.Gbar = 24 :=
  rotation_card BO48_contains_J (by rw [BO48_cardinality]) (by omega)

-- 八面体の回転像の全逆像は二項八面体群に等しい。
theorem BO48_preimage : BO48_binary.Gbar.comap su2ToSO3 = BO48_binary :=
  full_preimage BO48_contains_J

/-- §2.6.1　四元数表示。 -/
def BO48_quaternions : Subgroup U := Subgroup.closure {fSU J, fSU Bu, fSU Cu}

-- 二項八面体群の四元数への像を生成部分群で表す。
theorem BO48_quaternion_image : BO48_binary.map fSU = BO48_quaternions := by
  rw [BO48_binary, MonoidHom.map_closure]
  simp only [Set.image_insert_eq, Set.image_singleton, BO48_quaternions]

-- 二項八面体群の行列表示と四元数表示は同型である。
theorem BO48_quaternion_iso : Nonempty (↥(BO48_subgroup) ≃* ↥(BO48_quaternions)) := by
  rw [← BO48_matrices, ← BO48_quaternion_image]
  exact ⟨(BO48_binary.equivMapOfInjective su2ToSL faithful).symm.trans
    (BO48_binary.equivMapOfInjective fSU SU2_equiv_U.injective)⟩

-- C に対応する単位四元数を (1+i)/√2 と表す。
theorem quaternion_C : (fSU Cu).val =
    (⟨1/Real.sqrt 2,1/Real.sqrt 2,0,0⟩ : Quaternion ℝ) := by
  change SU2_to_U C.val = _
  simp [SU2_to_U,C,Complex.mul_re,Complex.mul_im]
  have h : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

-- 二項四面体群は二項八面体群の部分群である。
theorem contains_BT : BT24_subgroup ≤ BO48_subgroup := by
  rw [BT24_subgroup,Subgroup.closure_le]
  have hc : C ∈ BO48_subgroup := Subgroup.subset_closure (by simp)
  have hi := BO48_subgroup.mul_mem hc hc
  rw [C_sq] at hi
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨hi,Subgroup.subset_closure (by simp),Subgroup.subset_closure (by simp)⟩

-- 八面体型の生成元 C の冪と他の生成元との関係式をまとめる。
theorem BO48_relations : C^2 = i ∧ C^4 = -1 ∧ C^8 = 1 ∧
    (C^2*j)^2 = -1 ∧ (C^2*B)^3 = 1 ∧ (j*B)^3 = 1 := by
  obtain ⟨_,_,hij,_,hi,hj⟩ := BT24_relations
  have hc : C^2 = i := by rw [sq,C_sq]
  have h4 : C^4 = -1 := by rw [show 4 = 2*2 by decide,pow_mul,hc,sq,i_sq]
  rw [hc]
  exact ⟨rfl,h4,by rw [show 8 = 4*2 by decide,pow_mul,h4,sq]; simp,hij,hi,hj⟩

-- 4点を順に巡回させる置換を定める。
def BO48_p : Perm (Fin 4) := swap 0 1 * swap 1 2 * swap 2 3
-- 0 と 1 を交換する4点上の互換を定める。
def BO48_q : Perm (Fin 4) := swap 0 1

-- 4巡回置換と互換が対称群 S₄ 全体を生成することを示す。
set_option maxHeartbeats 2000000 in
theorem BO48_perm_group : Subgroup.closure {BO48_p,BO48_q} = (⊤ : Subgroup (Perm (Fin 4))) := by
  have hp : orderOf BO48_p = 4 := by
    apply (orderOf_eq_iff (by decide : 0 < 4)).mpr
    refine ⟨by decide,fun k hk hk' => ?_⟩
    interval_cases k <;> decide
  apply Subgroup.eq_of_le_of_card_ge
  · exact le_top
  · rw [Nat.card_congr (Subgroup.topEquiv).toEquiv,Nat.card_perm,Nat.card_fin]
    let b := BO48_p*(BO48_p*BO48_q)
    let r := BO48_q*b
    have h := triangle_lower (y := BO48_q) hp [1,BO48_q,BO48_p*BO48_q,b,BO48_p*b,r] (by
      have hx : BO48_p ∈ Subgroup.closure ({BO48_p,BO48_q} : Set (Perm (Fin 4))) := Subgroup.subset_closure (by simp)
      have hy : BO48_q ∈ Subgroup.closure ({BO48_p,BO48_q} : Set (Perm (Fin 4))) := Subgroup.subset_closure (by simp)
      have h1 := mul_mem hx hy
      have h2 : b ∈ Subgroup.closure {BO48_p,BO48_q} := mul_mem hx h1
      have h3 := mul_mem hx h2
      have h4 : r ∈ Subgroup.closure {BO48_p,BO48_q} := mul_mem hy h2
      simp [hy,h1,h2,h3,h4]) (by decide +kernel)
    exact h

-- 二項八面体群を C⁻¹ と CB の持ち上げで生成する。
theorem BO48_two_generators : BO48_binary = Subgroup.closure {Cu⁻¹,Cu*Bu} := by
  let P := Subgroup.closure ({Cu⁻¹,Cu*Bu} : Set (SU 2))
  have hc : Cu⁻¹ ∈ P := Subgroup.subset_closure (by simp)
  have hd : Cu ∈ P := P.inv_mem_iff.mp hc
  have hb : Bu ∈ P := by
    have he : Cu*Bu ∈ P := Subgroup.subset_closure (by simp)
    simpa using P.mul_mem hc he
  have hi : Iu ∈ P := by
    have h : Cu * Cu = Iu := faithful (by rw [map_mul]; exact C_sq)
    rw [← h]
    exact P.mul_mem hd hd
  apply le_antisymm
  · rw [BO48_binary,Subgroup.closure_le,Set.insert_subset_iff,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨triangle_recoverJ hi hb,hb,hd⟩
  · have h : Cu ∈ BO48_binary := Subgroup.subset_closure (by simp)
    rw [Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨BO48_binary.inv_mem h,BO48_binary.mul_mem h (Subgroup.subset_closure (by simp))⟩

/-- 二重被覆の像と原典の置換群との同型。 -/
theorem BO48_rotation_iso : Nonempty (BO48_binary.Gbar ≃* Perm (Fin 4)) := by
  have h2 : (C * B)^2 = -1 := by
    rw [sq,mul_assoc,← mul_assoc B,B_C_B,← C_sq,← mul_assoc,← mul_assoc,C_sq,mul_assoc,C_sq,i_sq]
  have he : Nonempty (BO48_binary.Gbar ≃* (⊤ : Subgroup (Perm (Fin 4)))) := by
    refine triangle_match_groups (by decide) triangle_bound4 BO48_two_generators BO48_perm_group.symm
      (triangle_kill (.inr ?_)) (triangle_kill (.inr ?_)) (triangle_kill (.inr ?_))
      (by decide) (by decide) (by decide) BO48_rotation_order ?_
    · rw [map_pow,map_inv,inv_pow]
      change (C ^ 4)⁻¹ = -1
      rw [BO48_relations.2.1]
      exact inv_eq_of_mul_eq_one_right (by simp)
    · rw [map_pow,map_mul]; exact h2
    · rw [inv_mul_cancel_left,map_pow]; exact BT24_relations.2.2.2.1
    · rw [Nat.card_congr (Subgroup.topEquiv).toEquiv,Nat.card_perm,Nat.card_fin]; decide
  exact he.map (fun f => f.trans Subgroup.topEquiv)

/-- §2.6.1　C² = i により、原典の四元数生成系に取り替えられる。 -/
theorem BO48_text_generators :
    BO48_quaternions = Subgroup.closure {fSU Cu,fSU J,textB} := by
  have hc : fSU Cu * fSU Cu = fSU Iu := by
    rw [← map_mul]
    exact congrArg fSU (faithful (by rw [map_mul]; exact C_sq))
  have h (L : Subgroup U) :
      BO48_quaternions ≤ L ↔ Subgroup.closure {fSU Cu,fSU J,textB} ≤ L := by
    simp only [BO48_quaternions,Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff,
      SetLike.mem_coe]
    have hi (ha : fSU Cu ∈ L) : fSU Iu ∈ L := hc ▸ L.mul_mem ha ha
    exact ⟨fun ⟨a,b,c⟩ => ⟨c,a,(textB_mem (hi c) a).mpr b⟩,
      fun ⟨a,b,c⟩ => ⟨b,(textB_mem (hi a) b).mp c,a⟩⟩
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

/-- 辺・面・頂点に対応する軌道はそれぞれ12点、8点、6点。 -/
theorem BO48_polyhedron : triangle_Solid BO48_binary.Gbar 12 8 6 4 :=
  triangle_solid (v := 6) (m := 4) (Or.inr (.inl ⟨rfl,rfl⟩)) BO48_rotation_order
    BO48_rotation_iso (swap 0 1 * swap 1 2) (swap 1 2 * swap 2 3) (by decide) (by decide) (by decide)

end
