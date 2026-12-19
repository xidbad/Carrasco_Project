import SL2.Theorem3.TraceTypes

/-! 極の軌道から二元生成の候補を選ぶ。 -/
open MatrixGroups MulAction
noncomputable section
namespace Binary

variable (K : Subgroup (SO 3)) [Finite K]

-- 極を固定する回転の持ち上げのうち、安定化群の位数で決まるトレースを持つ元を選ぶ。
lemma atPole (i : Orbits K) :
    ∃ x ∈ liftGroup K, su2ToSO3 x • i.out.val = i.out.val ∧ tr x = angle (indexOfAxis K i) := by
  let L := (stabilizer K i.out.val).map K.subtype
  have : Finite L := Finite.of_surjective _ (K.subtype.subgroupMap_surjective (stabilizer K i.out.val))
  have fix (g : L) : g.val • i.out.val = i.out.val := by
    obtain ⟨_,a,ha,rfl⟩ := g
    exact ha
  have : IsCyclic (liftGroup L) := cyclic_lift_of_fixed L i.out.val fix
  have hc : Nat.card (liftGroup L) = 2 * indexOfAxis K i := by
    rw [card_lift,indexOfAxis,pole_stabilizer]
    unfold L
    rw [Subgroup.card_map_of_injective K.subtype_injective]
  obtain ⟨c,h⟩ := cyclic (liftGroup L)
  rw [hc] at h
  have hg : gen (2 * indexOfAxis K i) ∈ (liftGroup L).map (MulAut.conj c).toMonoidHom :=
    h.symm ▸ Subgroup.mem_zpowers _
  obtain ⟨x,hx,he⟩ := hg
  have hx' : su2ToSO3 x ∈ L := hx
  obtain ⟨a,ha,ea⟩ := hx'
  refine ⟨x,show su2ToSO3 x ∈ K from ea ▸ a.property,fix ⟨_,hx⟩,?_⟩
  rw [← invariant c x,show MulAut.conj c x = _ from he,gen_tr]

/-- 位数3の回転には固定点が2つしかない。
p の軌道のうち固定されない点を選び、共役で p に戻す。 -/
lemma moving (p : Sphere) (hp : 2 < Nat.card (orbit K p))
    (i : Orbits K) (hi : indexOfAxis K i = 3) :
    ∃ z ∈ liftGroup K, su2ToSO3 z • p ≠ p ∧ tr z = 1 := by
  obtain ⟨x,hx,_,ht⟩ := atPole K i
  rw [hi,a3] at ht
  have hn : su2ToSO3 x ≠ 1 := by
    intro e
    rcases (kernel_iff _).mp e with rfl|rfl
    · norm_num [tr,q] at ht
    · rw [tr,show q minusI = -1 from congrArg Subtype.val fSU_minusI] at ht
      norm_num at ht
  obtain ⟨a,b,hab,_,h⟩ := two_poles _ hn
  have ex : ∃ g : K, su2ToSO3 x • (g • p) ≠ g • p := by
    by_contra! he
    have hl : orbit K p ⊆ ({a,b} : Set Sphere) := by
      rintro _ ⟨g,rfl⟩
      exact (h _).mp (he g)
    rw [Nat.card_coe_set_eq] at hp
    exact (not_le.mpr hp) ((Set.ncard_le_ncard hl).trans_eq (Set.ncard_pair hab))
  obtain ⟨g,hg⟩ := ex
  obtain ⟨u,hu⟩ := su2ToSO3_surjective g.val
  have hm : u ∈ liftGroup K := show su2ToSO3 u ∈ K from hu.symm ▸ g.property
  refine ⟨MulAut.conj u⁻¹ x,(liftGroup K).mul_mem ((liftGroup K).mul_mem
    ((liftGroup K).inv_mem hm) hx) ((liftGroup K).inv_mem ((liftGroup K).inv_mem hm)),
    ?_,(invariant _ _).trans ht⟩
  change su2ToSO3 (u⁻¹*x*(u⁻¹)⁻¹) • p ≠ p
  rw [inv_inv,map_mul,map_mul,map_inv,hu,mul_smul,mul_smul,ne_eq,inv_smul_eq_iff]
  exact hg

-- 多面体型の非恒等回転の持ち上げが取り得るトレースを極の安定化群から絞る。
omit [Finite K] in
lemma spectrum (e : Fin 3 ≃ Orbits K) (ha : indexOfAxis K (e 0) = 2)
    (hb : indexOfAxis K (e 1) = 3) {m : ℕ} (hc : indexOfAxis K (e 2) = m)
    (hm : m = 3 ∨ m = 4 ∨ m = 5) (x : SU 2) (hx : x ∈ liftGroup K)
    (hne : su2ToSO3 x ≠ 1) : Values m (tr x) := by
  let g : K := ⟨su2ToSO3 x,hx⟩
  obtain ⟨p,_,_,hp⟩ := pole_pair K g (fun h => hne (congrArg Subtype.val h))
  have hf : g ∈ stabilizer K p := by
    change p ∈ fixedBy (poles K) g
    rw [hp]; exact Set.mem_insert _ _
  obtain ⟨j,hj⟩ := e.surjective (Quotient.mk (orbitRel K (poles K)) p)
  have hr : orbitRel K (poles K) (e j).out p := Quotient.exact ((Quotient.out_eq _).trans hj)
  have he : Nat.card (stabilizer K p) = indexOfAxis K (e j) :=
    (Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel hr).toEquiv).symm
  have hpow : su2ToSO3 x ^ indexOfAxis K (e j) = 1 := by
    rw [← he]
    exact congrArg (fun t : K => t.val)
      (orderOf_dvd_iff_pow_eq_one.mp ((stabilizer K p).orderOf_dvd_natCard hf))
  obtain ⟨h2,h3,h4,h5⟩ := tracePower x hne
  unfold Values
  fin_cases j
  · change su2ToSO3 x ^ indexOfAxis K (e 0) = 1 at hpow
    rw [ha] at hpow; exact .inl (h2 hpow)
  · change su2ToSO3 x ^ indexOfAxis K (e 1) = 1 at hpow
    rw [hb] at hpow; exact .inr (Or.imp_right Or.inl (h3 hpow))
  · change su2ToSO3 x ^ indexOfAxis K (e 2) = 1 at hpow
    rw [hc] at hpow
    rcases hm with rfl|rfl|rfl
    · exact .inr (Or.imp_right Or.inl (h3 hpow))
    · rcases h4 hpow with h|h
      · exact .inl h
      · exact .inr (.inr (.inr (.inl ⟨rfl,h⟩)))
    · exact .inr (.inr (.inr (.inr ⟨rfl,h5 hpow⟩)))

/-- 多面体型の生成元のトレースは順に 2 cos(π/m), 0、積のトレースは 1。 -/
lemma solidPair (e : Fin 3 ≃ Orbits K) (ha : indexOfAxis K (e 0) = 2)
    (hb : indexOfAxis K (e 1) = 3) {m : ℕ} (hc : indexOfAxis K (e 2) = m)
    (hm : m = 3 ∨ m = 4 ∨ m = 5) (hn : 2*m < Nat.card K) :
    ∃ u ∈ liftGroup K, ∃ v ∈ liftGroup K, tr u = angle m ∧ tr v = 0 ∧ tr (u*v) = 1 := by
  let p := (e 2).out.val
  have hp : 2 < Nat.card (orbit K p) := by
    rw [vertex_card]
    have t := (orbit_data K (e 2)).2.2
    rw [hc] at t
    exact lt_of_mul_lt_mul_right (hn.trans_eq t.symm) (Nat.zero_le _)
  obtain ⟨x,hx,hf,ht⟩ := atPole K (e 2)
  rw [hc] at ht
  obtain ⟨z,hz,hmv,htz⟩ := moving K p hp (e 1) hb
  have val (y : SU 2) (hy : y ∈ liftGroup K) (hyf : su2ToSO3 y • p = p) :
      Values m (tr (y*z)) := by
    apply spectrum K e ha hb hc hm _ ((liftGroup K).mul_mem hy hz)
    intro he
    apply hmv
    apply MulAction.injective (su2ToSO3 y)
    dsimp only
    rw [← mul_smul,← map_mul,he,one_smul,hyf]
  exact selectPair hm _ x z hx hz ht htz (val _ hx hf)
    (val _ ((liftGroup K).inv_mem hx) (by rw [map_inv,inv_smul_eq_iff]; exact hf.symm))

-- 二面体型の全逆像から、標準生成元と同じトレースを持ち積のトレースが零となる二元を選ぶ。
lemma dihedralPair (e : Fin 3 ≃ Orbits K) (ha : indexOfAxis K (e 0) = 2)
    (hb : indexOfAxis K (e 1) = 2) (hs : size K (e 2) = 2) :
    ∃ x ∈ liftGroup K, ∃ y ∈ liftGroup K, tr x = angle (indexOfAxis K (e 2)) ∧
      tr y = 0 ∧ tr (x*y) = 0 := by
  let p := (e 2).out.val
  obtain ⟨x,hx,hf,ht⟩ := atPole K (e 2)
  have ex : ∃ g : K, g • p ≠ p := by
    by_contra! he
    have h : orbit K p = {p} := by
      ext a
      constructor
      · rintro ⟨g,rfl⟩; exact he g
      · rintro rfl; exact mem_orbit_self _
    have hc : Nat.card (orbit K p) = 2 := (vertex_card K _).trans hs
    rw [h,Nat.card_coe_set_eq,Set.ncard_singleton] at hc
    contradiction
  obtain ⟨g,hg⟩ := ex
  obtain ⟨y,hy⟩ := su2ToSO3_surjective g.val
  have hY : y ∈ liftGroup K := show su2ToSO3 y ∈ K from hy.symm ▸ g.property
  have zero (z : SU 2) (hz : z ∈ liftGroup K) (hm : su2ToSO3 z • p ≠ p) : tr z = 0 := by
    have hne : su2ToSO3 z ≠ 1 := by intro a; apply hm; rw [a,one_smul]
    have ho := dihedral_case K e ha hb hs ⟨_,hz⟩ hm
    apply (tracePower z hne).1
    exact congrArg (fun t : K => t.val) (show (⟨_,hz⟩ : K)^2 = 1 by
      exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ho))
  refine ⟨x,hx,y,hY,ht,zero y hY (by rw [hy]; exact hg),
    zero _ ((liftGroup K).mul_mem hx hY) ?_⟩
  rw [map_mul,hy,mul_smul]
  exact fun h => hg (MulAction.injective (su2ToSO3 x) (h.trans hf.symm))

end Binary
end
