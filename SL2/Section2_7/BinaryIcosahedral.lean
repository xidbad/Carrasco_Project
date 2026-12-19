import SL2.Common.PolyhedralRotations
import SL2.Section2_7.GoldenRatio

/-! # §2.7　交代群 A₅ と二十面体の回転群の対応 -/

open MatrixGroups Matrix Complex SpecialLinearGroup Equiv Quaternion

noncomputable section

-- 5点を順に巡回させる置換を定める。
def BI120_p : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4
-- 5点上で (0 1) と (2 3) の積を定める。
def BI120_q : Perm (Fin 5) := swap 0 1 * swap 2 3

-- 5巡回置換と二つの互換の積が交代群 A₅ 全体を生成することを示す。
set_option maxHeartbeats 2000000 in
theorem BI120_perm_group : Subgroup.closure {BI120_p,BI120_q} = alternatingGroup (Fin 5) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp : orderOf BI120_p = 5 := orderOf_eq_prime (by decide) (by decide)
  apply Subgroup.eq_of_le_of_card_ge
  · rw [Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    simp [BI120_p,BI120_q,Perm.mem_alternatingGroup,Perm.sign_swap (by decide : (0:Fin 5) ≠ 1),
      Perm.sign_swap (by decide : (1:Fin 5) ≠ 2),Perm.sign_swap (by decide : (2:Fin 5) ≠ 3),
      Perm.sign_swap (by decide : (3:Fin 5) ≠ 4)]
  · rw [nat_card_alternatingGroup,Nat.card_fin]
    let b := BI120_p*(BI120_p*BI120_q)
    let r := BI120_q*b
    let t := BI120_p*(BI120_p*r)
    let u := BI120_p*t
    have h := triangle_lower (y := BI120_q) hp [1,BI120_q,BI120_p*BI120_q,b,BI120_p*b,BI120_p*(BI120_p*b),r,BI120_p*r,t,u,BI120_p*u,BI120_q*u] (by
      have hx : BI120_p ∈ Subgroup.closure ({BI120_p,BI120_q} : Set (Perm (Fin 5))) := Subgroup.subset_closure (by simp)
      have hy : BI120_q ∈ Subgroup.closure ({BI120_p,BI120_q} : Set (Perm (Fin 5))) := Subgroup.subset_closure (by simp)
      have h1 := mul_mem hx hy
      have h2 : b ∈ Subgroup.closure {BI120_p,BI120_q} := mul_mem hx h1
      have h3 := mul_mem hx h2
      have h4 : r ∈ Subgroup.closure {BI120_p,BI120_q} := mul_mem hy h2
      have h5 := mul_mem hx h4
      have h6 : t ∈ Subgroup.closure {BI120_p,BI120_q} := mul_mem hx h5
      have h7 : u ∈ Subgroup.closure {BI120_p,BI120_q} := mul_mem hx h6
      simp [hy,h1,h2,h3,h4,h5,h6,h7,mul_mem hx h3,mul_mem hx h7,mul_mem hy h7]) (by decide +kernel)
    norm_num [Nat.factorial] at h ⊢
    exact h

/-- 二重被覆の像と原典の置換群との同型。 -/
theorem BI120_rotation_iso : Nonempty (BI120_binary.Gbar ≃* alternatingGroup (Fin 5)) := by
  refine triangle_match_groups (by decide) triangle_bound5 BI120_two_generators BI120_perm_group.symm
    (triangle_kill (.inl ?_)) (triangle_kill (.inr ?_)) (triangle_kill (.inl ?_))
    (by decide) (by decide) (by decide) BI120_rotation_order ?_
  · rw [map_pow]; exact D_five
  · rw [map_pow]; exact BI120_relations.2.2.1
  · rw [map_pow,map_mul]; exact DE_cube
  · rw [nat_card_alternatingGroup,Nat.card_fin]; decide

/-- 球面上の30点、20点、12点はそれぞれ指数2,3,5の15本、10本、6本の軸に対応。 -/
theorem BI120_polyhedron : triangle_Solid BI120_binary.Gbar 30 20 12 5 := by
  let a : alternatingGroup (Fin 5) := ⟨swap 0 1 * swap 1 2,by
    simp [Perm.mem_alternatingGroup,Perm.sign_swap (by decide : (0:Fin 5) ≠ 1),
      Perm.sign_swap (by decide : (1:Fin 5) ≠ 2)]⟩
  let b : alternatingGroup (Fin 5) := ⟨swap 1 2 * swap 2 3,by
    simp [Perm.mem_alternatingGroup,Perm.sign_swap (by decide : (1:Fin 5) ≠ 2),
      Perm.sign_swap (by decide : (2:Fin 5) ≠ 3)]⟩
  exact triangle_solid (v := 12) (m := 5) (Or.inr (.inr ⟨rfl,rfl⟩)) BI120_rotation_order BI120_rotation_iso a b
    (Subtype.ext (by decide +kernel)) (Subtype.ext (by decide +kernel))
    (fun h => (by decide +kernel : a.val*b.val ≠ b.val*a.val) (congrArg Subtype.val h))

end
