import SL2.Common.PolyhedralRotations
import SL2.«Section2.5».Matrices

/-! # §2.5　二項四面体群の四元数表示、交代群 A₄ と回転群の対応 -/

open MatrixGroups Matrix Complex SpecialLinearGroup MulAction Equiv

noncomputable section

def Iu : SU 2 := ⟨i.val, unitary_of_entries i (by simp [i]) (by simp [i])⟩

def BT24_binary : Subgroup (SU 2) := Subgroup.closure {Iu, J, Bu}

theorem BT24_matrices : BT24_binary.map su2ToSL = BT24_subgroup := by
  rw [BT24_binary,MonoidHom.map_closure]
  simp only [Set.image_insert_eq,Set.image_singleton]
  rfl

theorem BT24_cardinality : Nat.card BT24_binary = 24 :=
  (matrix_card (BT24_matrices)).trans (binary_tetrahedral_order)

theorem BT24_contains_J : J ∈ BT24_binary := Subgroup.subset_closure (by simp)

theorem BT24_rotation_order : Nat.card BT24_binary.Gbar = 12 :=
  rotation_card BT24_contains_J (by rw [BT24_cardinality]) (by omega)

theorem BT24_preimage : BT24_binary.Gbar.comap su2ToSO3 = BT24_binary :=
  full_preimage BT24_contains_J

/-- §2.5.1　四元数表示。 -/
def BT24_quaternions : Subgroup U := Subgroup.closure {fSU Iu, fSU J, fSU Bu}

theorem BT24_quaternion_image : BT24_binary.map fSU = BT24_quaternions := by
  rw [BT24_binary, MonoidHom.map_closure]
  simp only [Set.image_insert_eq, Set.image_singleton, BT24_quaternions]

theorem BT24_quaternion_iso : Nonempty (↥(BT24_subgroup) ≃* ↥(BT24_quaternions)) := by
  rw [← BT24_matrices, ← BT24_quaternion_image]
  exact ⟨(BT24_binary.equivMapOfInjective su2ToSL faithful).symm.trans
    (BT24_binary.equivMapOfInjective fSU SU2_equiv_U.injective)⟩

theorem quaternion_i : (fSU Iu).val = (⟨0,1,0,0⟩ : Quaternion ℝ) := by
  change SU2_to_U i.val = _
  simp [SU2_to_U,i]

theorem BT24_relations : i ^ 2 = -1 ∧ j ^ 2 = -1 ∧ (i*j)^2 = -1 ∧ B^3 = -1 ∧
    (i*B)^3 = 1 ∧ (j*B)^3 = 1 := by
  refine ⟨by rw [sq,i_sq],by rw [sq,j_sq],?_,by rw [pow_succ,sq,B_cube],?_,?_⟩
  all_goals
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [i,j,B,pow_succ,Matrix.mul_fin_two] <;> ring_nf <;>
      norm_num [I_sq] <;> ring

def BT24_p : Perm (Fin 4) := swap 0 1 * swap 1 2
def BT24_q : Perm (Fin 4) := swap 0 1 * swap 2 3

theorem BT24_perm_group : Subgroup.closure {BT24_p,BT24_q} = alternatingGroup (Fin 4) := by
  have hp : orderOf BT24_p = 3 := orderOf_eq_prime (by decide) (by decide)
  apply Subgroup.eq_of_le_of_card_ge
  · rw [Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    simp [BT24_p,BT24_q,Perm.mem_alternatingGroup,Perm.sign_swap (by decide : (0:Fin 4) ≠ 1),
      Perm.sign_swap (by decide : (1:Fin 4) ≠ 2),Perm.sign_swap (by decide : (2:Fin 4) ≠ 3)]
  · rw [nat_card_alternatingGroup,Nat.card_fin]
    have h := triangle_lower (y := BT24_q) hp [1,BT24_q,BT24_p*BT24_q,BT24_p*(BT24_p*BT24_q)] (by
      have hx : BT24_p ∈ Subgroup.closure ({BT24_p,BT24_q} : Set (Perm (Fin 4))) := Subgroup.subset_closure (by simp)
      have hy : BT24_q ∈ Subgroup.closure ({BT24_p,BT24_q} : Set (Perm (Fin 4))) := Subgroup.subset_closure (by simp)
      simp [hx,hy,mul_mem]) (by decide)
    exact h

theorem triangle_recoverJ {P : Subgroup (SU 2)} (hi : Iu ∈ P) (hb : Bu ∈ P) :
    J ∈ P := by
  have h : Bu * Iu = J * Bu := by
    apply faithful
    rw [map_mul,map_mul]
    exact B_i
  have he := P.mul_mem hb hi
  rw [h] at he
  simpa using P.mul_mem he (P.inv_mem hb)

theorem BT24_two_generators : BT24_binary = Subgroup.closure {Bu,Iu} := by
  let P := Subgroup.closure ({Bu,Iu} : Set (SU 2))
  have hi : Iu ∈ P := Subgroup.subset_closure (by simp)
  have hb : Bu ∈ P := Subgroup.subset_closure (by simp)
  apply le_antisymm
  · rw [BT24_binary,Subgroup.closure_le,Set.insert_subset_iff,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨hi,triangle_recoverJ hi hb,hb⟩
  · apply Subgroup.closure_mono
    simp [Set.insert_subset_iff]

/-- 二重被覆の像と原典の置換群との同型。 -/
theorem BT24_rotation_iso : Nonempty (BT24_binary.Gbar ≃* alternatingGroup (Fin 4)) := by
  refine triangle_match_groups (by decide) triangle_bound3 BT24_two_generators BT24_perm_group.symm
    (triangle_kill (.inr ?_)) (triangle_kill (.inr ?_)) (triangle_kill (.inl ?_))
    (by decide) (by decide) (by decide) BT24_rotation_order ?_
  · rw [map_pow]; exact BT24_relations.2.2.2.1
  · rw [map_pow]; exact BT24_relations.1
  · rw [map_pow,map_mul]
    change (B*i)^3 = 1
    apply mul_left_cancel (a := i)
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc,mul_one] using
      congrArg (fun x => x*i) BT24_relations.2.2.2.2.1
  · rw [nat_card_alternatingGroup,Nat.card_fin]; decide

/-- 原典 pp. 25,27 の (1+i−j+k)/2。既存の行列 B は (1+i+j+k)/2 に対応する。 -/
def textB : U := fSU Iu * fSU J * (fSU Bu)⁻¹

theorem textB_coordinates : textB.val =
    (⟨1/2,1/2,-1/2,1/2⟩ : Quaternion ℝ) := by
  change (fSU Iu).val * (fSU J).val * star (fSU Bu).val = _
  rw [quaternion_i,J_quat,quaternion_B]
  apply Quaternion.ext <;> norm_num

theorem textB_mem {L : Subgroup U} (hi : fSU Iu ∈ L) (hj : fSU J ∈ L) :
    textB ∈ L ↔ fSU Bu ∈ L := by
  rw [textB,L.mul_mem_cancel_left (L.mul_mem hi hj),L.inv_mem_iff]

theorem BT24_text_generators :
    BT24_quaternions = Subgroup.closure {fSU Iu,fSU J,textB} := by
  have h (L : Subgroup U) :
      BT24_quaternions ≤ L ↔ Subgroup.closure {fSU Iu,fSU J,textB} ≤ L := by
    simp only [BT24_quaternions,Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff,
      SetLike.mem_coe]
    exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,(textB_mem a b).mpr c⟩,
      fun ⟨a,b,c⟩ => ⟨a,b,(textB_mem a b).mp c⟩⟩
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

/-- 辺・面・頂点に対応する軌道はそれぞれ6点、4点、4点。 -/
theorem BT24_polyhedron : triangle_Solid BT24_binary.Gbar 6 4 4 3 := by
  let a : alternatingGroup (Fin 4) := ⟨BT24_p,by
    rw [← BT24_perm_group]; exact Subgroup.subset_closure (by simp)⟩
  let b : alternatingGroup (Fin 4) := ⟨swap 1 2 * swap 2 3,by
    simp [Perm.mem_alternatingGroup,Perm.sign_swap (by decide : (1:Fin 4) ≠ 2),
      Perm.sign_swap (by decide : (2:Fin 4) ≠ 3)]⟩
  exact triangle_solid (v := 4) (m := 3) (Or.inl ⟨rfl,rfl⟩) BT24_rotation_order BT24_rotation_iso a b
    (Subtype.ext (by decide +kernel)) (Subtype.ext (by decide +kernel))
    (fun h => (by decide +kernel : a.val*b.val ≠ b.val*a.val) (congrArg Subtype.val h))

end
