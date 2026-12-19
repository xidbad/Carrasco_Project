import SL2.Section2_2.OrbitCount

/-! # §2.2 Step 2　二面体型と多面体型の頂点軌道 -/

open Matrix MatrixGroups Quaternion MulAction

noncomputable section

variable (K : Subgroup (SO 3)) [Finite K]

-- 球面上の点の軌道の大きさと安定化群の位数の積は群の位数に等しい。
omit [Finite K] in
theorem sphere_orbit_card (x : Sphere) :
    Nat.card (orbit K x) * Nat.card (stabilizer K x) = Nat.card K := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer K x)]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

-- 極を極全体の元と見ても球面上の点と見ても安定化群は同じである。
omit [Finite K] in
theorem pole_stabilizer (x : poles K) :
    stabilizer K x = stabilizer K x.val := by
  ext g
  exact Subtype.ext_iff

-- 極の代表点の球面上の軌道の大きさが極の集合で数えた値と一致する。
omit [Finite K] in
theorem vertex_card (i : Orbits K) :
    Nat.card (orbit K i.out.val) = size K i := by
  rw [size, Nat.card_congr (orbitEquivQuotientStabilizer K i.out),
    pole_stabilizer, Nat.card_congr (orbitEquivQuotientStabilizer K i.out.val)]

/-- 球面上の点の安定化群は巡回群。 -/
theorem cyclic_stabilizer (x : Sphere) : IsCyclic (stabilizer K x) := by
  let H := (stabilizer K x).map K.subtype
  have : Finite H := Finite.of_surjective _ (K.subtype.subgroupMap_surjective (stabilizer K x))
  have hc : IsCyclic (liftGroup H) := cyclic_lift_of_fixed H x (by
    rintro ⟨_,g,hg,rfl⟩
    exact hg)
  have hi : IsCyclic H := by
    rw [← image_lift H]
    exact isCyclic_of_surjective _ (su2ToSO3.subgroupMap_surjective (liftGroup H))
  let e : stabilizer K x ≃* H := Subgroup.equivMapOfInjective _ _ K.subtype_injective
  exact isCyclic_of_surjective _ e.symm.surjective

/-- 頂点数と頂点の周りの回転の位数。 -/
def Polyhedral (v m : ℕ) : Prop :=
  (v = 4 ∧ m = 3) ∨ (v = 6 ∧ m = 4) ∨ (v = 12 ∧ m = 5)

-- 多面体型の頂点数に等しい大きさの軌道では安定化群の位数が対応する上限以下になる。
theorem degree_bound (i : Orbits K) {v m : ℕ} (hp : Polyhedral v m)
    (hv : size K i = v) : indexOfAxis K i ≤ m := by
  classical
  have hv3 : 3 ≤ v := by unfold Polyhedral at hp; omega
  obtain ⟨_,hm,he⟩ := orbit_data K i
  rw [hv] at he
  have hn : 1 < Nat.card K := by nlinarith
  rcases orbit_count K hn with h2 | h3
  · let _ := Fintype.ofFinite (Orbits K)
    have hs := count_poles K
    rw [h2] at hs
    have hl : size K i ≤ ∑ j : Orbits K, size K j :=
      Finset.single_le_sum (f := size K) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  obtain ⟨e,ha,hb⟩ := three_orbits K h3
  obtain ⟨j,rfl⟩ := e.surjective i
  have hm3 : 3 ≤ m := by unfold Polyhedral at hp; omega
  fin_cases j
  · exact ha.le.trans (by omega)
  · change indexOfAxis K (e 1) ≤ m
    rcases hb with ⟨h,_,_⟩ | ⟨h,_⟩ <;> omega
  · change v * indexOfAxis K (e 2) = _ at he
    change indexOfAxis K (e 2) ≤ m
    rcases hb with ⟨_,_,hn⟩ | ⟨_,⟨hc,hn⟩ | ⟨hc,hn⟩ | ⟨hc,hn⟩⟩
    · nlinarith
    all_goals rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

/-- 4,6,12 点の軌道を持つとき、安定化群の位数はそれぞれ高々 3,4,5。 -/
theorem vertex_bound (x : Sphere) {v m : ℕ} (hp : Polyhedral v m)
    (hv : Nat.card (orbit K x) = v) : Nat.card K ≤ v*m := by
  have he := sphere_orbit_card K x
  rw [hv] at he
  rw [← he]
  apply Nat.mul_le_mul_left
  by_cases h : 1 < Nat.card (stabilizer K x)
  · have : Nontrivial (stabilizer K x) := Finite.one_lt_card_iff_nontrivial.mp h
    obtain ⟨g,hg⟩ := exists_ne (1 : stabilizer K x)
    let p : poles K := ⟨x,g.val,fun he => hg (Subtype.ext he),g.property⟩
    let i : Orbits K := Quotient.mk _ p
    have hr : orbitRel K (poles K) i.out p := Quotient.exact (Quotient.out_eq i)
    have hi : indexOfAxis K i = Nat.card (stabilizer K x) := by
      rw [indexOfAxis,Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel hr).toEquiv,
        pole_stabilizer]
    have hs := (orbit_data K i).2.2
    rw [hi,← he] at hs
    rw [← hi]
    exact degree_bound K i hp (Nat.eq_of_mul_eq_mul_right (by omega) hs)
  unfold Polyhedral at hp
  omega

/-- 頂点集合を保つ回転の全体。 -/
def rotations (V : Set Sphere) : Subgroup (SO 3) where
  carrier := {g | ∀ x, g • x ∈ V ↔ x ∈ V}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x
    rw [mul_smul]
    exact (hg _).trans (hh _)
  inv_mem' := by
    intro g hg x
    simpa using (hg (g⁻¹ • x)).symm

-- 3点以上からなる有限な球面上の集合を保つ回転群は有限である。
theorem finite_rotations (V : Set Sphere) [Finite V] (hv : 2 < Nat.card V) :
    Finite (rotations V) := by
  let f : rotations V → V → V :=
    fun g x => ⟨g.val • x.val,(g.property _).mpr x.property⟩
  apply Finite.of_injective f
  intro g h he
  apply Subtype.ext
  by_contra hne
  obtain ⟨a,b,hab,_,hp⟩ := two_poles (h.val⁻¹ * g.val) (by
    rw [Ne,inv_mul_eq_one]; exact Ne.symm hne)
  have hl : V ⊆ ({a,b} : Set Sphere) := by
    intro x hx
    apply (hp x).mp
    rw [mul_smul,inv_smul_eq_iff]
    exact congrArg Subtype.val (congrFun he ⟨x,hx⟩)
  have hh := Set.ncard_le_ncard hl
  rw [Set.ncard_pair hab,← Nat.card_coe_set_eq] at hh
  omega

/-- この軌道を保つ回転はすべてもとの群に入る。 -/
theorem full_rotations (x : Sphere) {v m : ℕ} (hp : Polyhedral v m)
    (hv : Nat.card (orbit K x) = v) (hn : Nat.card K = v*m) :
    K = rotations (orbit K x) := by
  let L := rotations (orbit K x)
  have hl : K ≤ L := by
    intro g hg y
    change (⟨g,hg⟩ : K) • y ∈ orbit K x ↔ y ∈ orbit K x
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨(⟨g,hg⟩ : K)⁻¹ * a,by dsimp only at ha ⊢; rw [mul_smul,ha,inv_smul_smul]⟩
    · rintro ⟨a,rfl⟩
      exact ⟨(⟨g,hg⟩ : K) * a,mul_smul _ _ _⟩
  have : Finite (orbit K x) := (Set.finite_range (fun g : K => g • x)).to_subtype
  have hf : Finite L := finite_rotations (orbit K x) (by unfold Polyhedral at hp; omega)
  have hor : orbit L x = orbit K x := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact (a.property x).mpr (mem_orbit_self x)
    · rintro ⟨a,rfl⟩
      exact ⟨⟨a.val,hl a.property⟩,rfl⟩
  exact Subgroup.eq_of_le_of_card_ge hl
    ((vertex_bound L x hp (by rw [hor,hv])).trans_eq hn.symm)

omit [Finite K] in
/-- 二面体型では指数2の巡回部分群の外にある元はすべて位数2。 -/
theorem dihedral_case (e : Fin 3 ≃ Orbits K)
    (ha : indexOfAxis K (e 0) = 2) (hb : indexOfAxis K (e 1) = 2)
    (hs : size K (e 2) = 2) (g : K) (hg : g • (e 2).out.val ≠ (e 2).out.val) :
    orderOf g = 2 := by
  have hne : g ≠ 1 := by intro h; apply hg; rw [h, one_smul]
  obtain ⟨p,q,_,hp⟩ := pole_pair K g hne
  have hfix : g • p = p := by
    change p ∈ fixedBy (poles K) g
    rw [hp]
    exact Set.mem_insert _ _
  obtain ⟨j,hj⟩ := e.surjective (Quotient.mk (orbitRel K (poles K)) p)
  have hr : orbitRel K (poles K) (e j).out p := Quotient.exact ((Quotient.out_eq _).trans hj)
  have he : Nat.card (stabilizer K p) = indexOfAxis K (e j) :=
    (Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel hr).toEquiv).symm
  have h2 : Nat.card (stabilizer K p) = 2 := by
    fin_cases j
    · exact he.trans ha
    · exact he.trans hb
    · change orbitRel K (poles K) (e 2).out p at hr
      have ho : orbit K (e 2).out = orbit K p := orbit_eq_iff.mpr hr
      rw [size,ho,Nat.card_coe_set_eq] at hs
      obtain ⟨a,b,_,hab⟩ := Set.ncard_eq_two.mp hs
      have hx : (e 2).out ∈ orbit K p := hr
      have hy : g • (e 2).out ∈ orbit K p := by
        rw [← ho]
        exact ⟨g,rfl⟩
      have hp' : p ∈ orbit K p := mem_orbit_self p
      have hxp : (e 2).out ≠ p := by
        intro h
        apply hg
        exact congrArg (fun z : poles K => z.val) (by rw [h]; exact hfix :
          g • (e 2).out = (e 2).out)
      have hyp : g • (e 2).out ≠ p := fun h => hxp (MulAction.injective g (h.trans hfix.symm))
      simp only [hab,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy hp'
      exfalso
      apply hg
      have h : g • (e 2).out = (e 2).out := by grind
      exact congrArg (fun z : poles K => z.val) h
  apply orderOf_eq_prime _ hne
  exact orderOf_dvd_iff_pow_eq_one.mp (h2 ▸ (stabilizer K p).orderOf_dvd_natCard
    (show g ∈ stabilizer K p from hfix))


/-- 2点軌道を保つ二面体型、または 4,6,12 頂点の回転群。 -/
theorem vertex_orbits (hd : ThreeOrbitData K) :
    ∃ x : Sphere, IsCyclic (stabilizer K x) ∧
      ((Nat.card (orbit K x) = 2 ∧ Nat.card K = 2 * Nat.card (stabilizer K x) ∧
        ∀ g : K, g • x ≠ x → orderOf g = 2) ∨
        (Polyhedral (Nat.card (orbit K x)) (Nat.card (stabilizer K x)) ∧
          K = rotations (orbit K x))) := by
  obtain ⟨e,ha,hb⟩ := hd
  let i := e 2
  refine ⟨i.out.val,cyclic_stabilizer K _,?_⟩
  have hs : Nat.card (stabilizer K i.out.val) = indexOfAxis K (e 2) :=
    congrArg Nat.card (congrArg (fun H : Subgroup K => ↥H) (pole_stabilizer K i.out).symm)
  have hn := sphere_orbit_card K i.out.val
  rw [hs] at hn ⊢
  rcases hb with ⟨hb,hc,he⟩ | ⟨_,h⟩
  · have hv := Nat.eq_of_mul_eq_mul_right (by omega : 0 < indexOfAxis K (e 2)) (hn.trans he)
    exact .inl ⟨hv,he,dihedral_case K e ha hb ((vertex_card K i).symm.trans hv)⟩
  have hp : Polyhedral (Nat.card (orbit K i.out.val)) (indexOfAxis K (e 2)) := by
    unfold Polyhedral
    rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] at hn ⊢ <;> omega
  exact .inr ⟨hp,full_rotations K i.out.val hp rfl hn.symm⟩

end
