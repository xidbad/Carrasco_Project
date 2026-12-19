import SL2.Common.TriangleGroups
import SL2.Common.UnitaryGenerators
import SL2.Section2_2.Polyhedra

/-! # §§2.5–2.7　二重被覆の像と置換群の同型、辺・面・頂点に対応する軌道 -/

open MatrixGroups Matrix Complex SpecialLinearGroup MulAction Equiv

noncomputable section

-- 行列表示が ±I₂ の元は二重被覆で恒等回転に移る。
theorem triangle_kill {a : SU 2} (ha : su2ToSL a = 1 ∨ su2ToSL a = -1) : su2ToSO3 a = 1 := by
  rw [kernel_iff]
  exact ha.imp (fun h => faithful h) (fun h => faithful h)

-- 三角群の関係式と位数の一致から回転群と比較対象の群の同型を得る。
theorem triangle_match_groups {L : Type} [Group L] {n k : ℕ} (hn : 0 < n) (h : triangle_Bound n k)
    {P : Subgroup (SU 2)} {Q : Subgroup L} {x y : SU 2} {a b : L}
    (hp : P = Subgroup.closure {x,y}) (hq : Q = Subgroup.closure {a,b})
    (hx : su2ToSO3 (x^n) = 1) (hy : su2ToSO3 (y^2) = 1) (ht : su2ToSO3 ((x*y)^3) = 1)
    (ha : a^n = 1) (hb : b^2 = 1) (hc : (a*b)^3 = 1)
    (hG : Nat.card P.Gbar = k*n) (hL : Nat.card Q = k*n) :
    Nonempty (P.Gbar ≃* Q) := by
  have he : P.Gbar = Subgroup.closure {su2ToSO3 x,su2ToSO3 y} := by
    rw [Subgroup.Gbar,hp,MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]
  rw [he] at hG ⊢
  rw [hq] at hL ⊢
  rw [map_pow] at hx hy
  rw [map_pow,map_mul] at ht
  exact triangle_compare hn h hx hy ht ha hb hc hG hL

/-- 回転軸の両端を数える。順に辺の中点、面の中心、頂点に対応する軌道。 -/
def triangle_Solid (K : Subgroup (SO 3)) (edges faces vertices degree : ℕ) : Prop :=
  ∃ e : Fin 3 ≃ Orbits K,
    indexOfAxis K (e 0) = 2 ∧ size K (e 0) = edges ∧
    indexOfAxis K (e 1) = 3 ∧ size K (e 1) = faces ∧
    indexOfAxis K (e 2) = degree ∧ size K (e 2) = vertices ∧
    K = rotations (orbit K (e 2).out.val)

-- 同じ巡回部分群に属する二元は可換である。
theorem triangle_cyclic_comm {G : Type} [Group G] [IsCyclic G] (g h : G) :
    g*h = h*g := by
  let : CommGroup G := IsCyclic.commGroup
  exact mul_comm g h

/-- 二つの可換でない3回回転があるので巡回型・二面体型ではない。 -/
theorem triangle_solid {K : Subgroup (SO 3)} {L : Type} [Group L]
    {v m : ℕ} (hp : Polyhedral v m) (hn : Nat.card K = v*m)
    (iso : Nonempty (K ≃* L)) (a b : L) (ha : a^3 = 1) (hb : b^3 = 1)
    (hne : a*b ≠ b*a) :
    triangle_Solid K (v*m/2) (v*m/3) v m := by
  have hv : 0 < v*m := by rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have : Finite K := Nat.finite_of_card_ne_zero (hn.symm ▸ hv.ne')
  obtain ⟨f⟩ := iso
  let x := f.symm a
  let y := f.symm b
  have hxy : x*y ≠ y*x := by
    unfold x y
    rw [← map_mul,← map_mul]
    exact fun h => hne (f.symm.injective h)
  rcases five_types K with ⟨hc,_⟩ | ⟨e,h2,h⟩
  · exact (hxy (triangle_cyclic_comm _ _)).elim
  have h0 := (orbit_data K (e 0)).2.2
  have h1 := (orbit_data K (e 1)).2.2
  have h3 := (orbit_data K (e 2)).2.2
  rcases h with ⟨h',hc,he⟩ | ⟨h',hd⟩
  · have hs : size K (e 2) = 2 := Nat.eq_of_mul_eq_mul_right (by omega) (h3.trans he)
    have hf (g : L) (hg : g^3 = 1) : f.symm g ∈ stabilizer K (e 2).out.val := by
      rw [mem_stabilizer_iff]
      by_contra hh
      have hdiv := orderOf_dvd_of_pow_eq_one (show (f.symm g)^3 = 1 by rw [← map_pow,hg,map_one])
      rw [dihedral_case K e h2 h' hs _ hh] at hdiv
      exact (by decide : ¬2 ∣ (3:ℕ)) hdiv
    have := cyclic_stabilizer K (e 2).out.val
    exact (hxy (congrArg (fun g : stabilizer K (e 2).out.val => g.val)
      (triangle_cyclic_comm ⟨x,hf a ha⟩ ⟨y,hf b hb⟩))).elim
  have hm : indexOfAxis K (e 2) = m := by
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  rw [hm,hn] at h3
  have hs := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left hv) h3
  rw [h2,hn] at h0
  rw [h',hn] at h1
  exact ⟨e,h2,by omega,h',by omega,hm,hs,full_rotations K _ hp
    ((vertex_card K (e 2)).trans hs) hn⟩

end
