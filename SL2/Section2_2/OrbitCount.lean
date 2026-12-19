import Mathlib.Data.Fin.Tuple.Sort
import SL2.Section2_2.SphereAction
import SL2.Section2_2.CoverSubgroups

/-! # §2.2 Step 2　極の軌道数と安定化群の位数による場合分け -/

open Matrix MatrixGroups Quaternion MulAction

noncomputable section

variable (K : Subgroup (SO 3)) [Finite K]

-- 極全体を回転群 K の作用による軌道に分けた商集合を表す。
abbrev Orbits := orbitRel.Quotient K (poles K)
-- 指定した極の軌道に含まれる点の数を定める。
def size (i : Orbits K) := Nat.card (orbit K i.out)
-- 軌道の代表となる極の安定化群の位数を定める。
def indexOfAxis (i : Orbits K) := Nat.card (stabilizer K i.out)

-- 軌道の大きさと安定化群の位数の下界、およびその積が群の位数になることを示す。
theorem orbit_data (i : Orbits K) :
    0 < size K i ∧ 2 ≤ indexOfAxis K i ∧ size K i * indexOfAxis K i = Nat.card K := by
  obtain ⟨g,hg,h⟩ := i.out.property
  have : Nontrivial (stabilizer K i.out) :=
    ⟨⟨⟨g, Subtype.ext h⟩,1,fun he => hg (congrArg Subtype.val he)⟩⟩
  have : Nonempty (orbit K i.out) := ⟨⟨_,mem_orbit_self i.out⟩⟩
  refine ⟨Nat.card_pos, Finite.one_lt_card, ?_⟩
  rw [size,indexOfAxis,Nat.card_congr (orbitEquivQuotientStabilizer K i.out)]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

/-- Burnside の補題。恒等元は球面上のすべての極を固定し、他の元は2点ずつ固定する。 -/
theorem count_poles [Fintype (Orbits K)] :
    (∑ i : Orbits K, size K i) + 2 * Nat.card K =
      Nat.card (Orbits K) * Nat.card K + 2 := by
  classical
  let := Fintype.ofFinite K
  let := Fintype.ofFinite (poles K)

  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group K (poles K)
  have hfix (g : K) : Fintype.card (fixedBy (poles K) g) =
      if g = 1 then Fintype.card (poles K) else 2 := by
    split
    · subst g
      simp [fixedBy]
    · obtain ⟨x,y,hxy,he⟩ := pole_pair K g (by assumption)
      rw [← Nat.card_eq_fintype_card, he, Nat.card_coe_set_eq]
      exact Set.ncard_pair hxy
  have hsum : Fintype.card (poles K) = ∑ i : Orbits K, size K i := by
    rw [Fintype.card_congr (selfEquivSigmaOrbits K (poles K)), Fintype.card_sigma]
    simp [size, Nat.card_eq_fintype_card]
  simp_rw [hfix] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : K))] at h
  have ht : (∑ g ∈ Finset.univ.erase (1 : K), if g = 1 then Fintype.card (poles K) else 2)
      = (Fintype.card K - 1) * 2 := by
    trans ∑ _g ∈ Finset.univ.erase (1 : K), 2
    · exact Finset.sum_congr rfl fun g hg => ite_eq_right (Finset.mem_erase.mp hg).1
    · simp
  rw [ht, ite_eq_left rfl] at h
  rw [← hsum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  change _ = Fintype.card (Orbits K) * Fintype.card K at h
  have := Fintype.card_pos (α := K)
  omega

/-- 軌道数は2または3。 -/
theorem orbit_count (hn : 1 < Nat.card K) :
    Nat.card (Orbits K) = 2 ∨ Nat.card (Orbits K) = 3 := by
  classical
  let _ := Fintype.ofFinite (Orbits K)
  have h := count_poles K
  have hb : 2 * (∑ i : Orbits K, size K i) ≤ Nat.card (Orbits K) * Nat.card K := by
    rw [Finset.mul_sum, Nat.card_eq_fintype_card, ← Finset.card_univ, ← smul_eq_mul,
      ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨_,hi,he⟩ := orbit_data K i
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hi).trans_eq he
  by_cases h4 : 4 ≤ Nat.card (Orbits K)
  · have := Nat.mul_le_mul_right (Nat.card K) h4
    omega
  by_cases h1 : Nat.card (Orbits K) ≤ 1
  · have := Nat.mul_le_mul_right (Nat.card K) h1
    by_cases h0 : Nat.card (Orbits K) = 0
    · rw [h0,zero_mul] at h
      omega
    have : Nonempty (Orbits K) := Nat.card_pos_iff.mp (by omega) |>.1
    have hp : 0 < ∑ i : Orbits K, size K i :=
      Finset.sum_pos (fun i _ => (orbit_data K i).1) Finset.univ_nonempty
    omega
  omega

/-- 三つの軌道の安定化群の位数と回転群の位数。
順に二面体型、四面体型、八面体型、二十面体型。 -/
def Signature (N a b c : ℕ) : Prop :=
  a = 2 ∧ ((b = 2 ∧ 2 ≤ c ∧ N = 2*c) ∨
    (b = 3 ∧ ((c = 3 ∧ N = 12) ∨ (c = 4 ∧ N = 24) ∨ (c = 5 ∧ N = 60))))

-- 3軌道の数え上げの等式から安定化群の位数の組を4種類に絞る。
theorem solve_three {N a b c x y z : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hx : x*a = N) (hy : y*b = N) (hz : z*c = N)
    (hs : x+y+z = N+2) : Signature N a b c := by
  have h2 : a = 2 := by
    by_contra! h
    have h3 : 3 ≤ a := by omega
    have := Nat.mul_le_mul_left x h3
    have := Nat.mul_le_mul_left y (h3.trans hab)
    have := Nat.mul_le_mul_left z ((h3.trans hab).trans hbc)
    omega
  subst a
  refine ⟨rfl, ?_⟩
  by_cases hb : b = 2
  · subst b
    have : z = 2 := by omega
    subst z
    exact .inl ⟨rfl,hbc,by omega⟩
  have h3 : b = 3 := by
    by_contra! h
    have h4 : 4 ≤ b := by omega
    have := Nat.mul_le_mul_left y h4
    have := Nat.mul_le_mul_left z (h4.trans hbc)
    omega
  subst b
  have h5 : c ≤ 5 := by
    by_contra! h
    have := Nat.mul_le_mul_left z h
    omega
  right
  refine ⟨rfl,?_⟩
  interval_cases c <;> omega

-- 極が3軌道をなすとき、安定化群の位数が分類条件を満たすように軌道を並べる。
theorem three_orbits (h : Nat.card (Orbits K) = 3) :
    ∃ e : Fin 3 ≃ Orbits K, Signature (Nat.card K)
      (indexOfAxis K (e 0)) (indexOfAxis K (e 1)) (indexOfAxis K (e 2)) := by
  classical
  let _ := Fintype.ofFinite (Orbits K)
  let f := (Fintype.equivFinOfCardEq (show Fintype.card (Orbits K) = 3 by
    rwa [← Nat.card_eq_fintype_card])).symm
  let e := (Tuple.sort (indexOfAxis K ∘ f)).trans f
  have hm : Monotone (indexOfAxis K ∘ e) := Tuple.monotone_sort (indexOfAxis K ∘ f)
  have hs := count_poles K
  rw [h, ← Equiv.sum_comp e (size K), Fin.sum_univ_three] at hs
  exact ⟨e, solve_three (orbit_data K (e 0)).2.1
    (hm (show (0 : Fin 3) ≤ 1 by decide)) (hm (show (1 : Fin 3) ≤ 2 by decide))
    (orbit_data K (e 0)).2.2 (orbit_data K (e 1)).2.2 (orbit_data K (e 2)).2.2 (by omega)⟩

-- 極が2軌道をなすとき群全体が固定する球面上の点が存在する。
theorem two_orbits (h : Nat.card (Orbits K) = 2) :
    ∃ x : Sphere, ∀ g : K, g.val • x = x := by
  classical
  let _ := Fintype.ofFinite (Orbits K)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Orbits K) = 2 by
    rwa [← Nat.card_eq_fintype_card])).symm
  have hs := count_poles K
  rw [h, ← Equiv.sum_comp e (size K), Fin.sum_univ_two] at hs
  obtain ⟨h0,_,he⟩ := orbit_data K (e 0)
  have h1 := (orbit_data K (e 1)).1
  have : size K (e 0) = 1 := by omega
  rw [this,one_mul] at he
  refine ⟨(e 0).out.val,fun g => ?_⟩
  have hg : g ∈ stabilizer K (e 0).out := by
    rw [Subgroup.eq_top_of_card_eq _ he]
    trivial
  exact congrArg (fun p : poles K => p.val) (show g • (e 0).out = (e 0).out from hg)

/-- 共通の固定点があれば、全逆像も巡回群になる。 -/
theorem cyclic_lift_of_fixed (x : Sphere) (hx : ∀ g : K, g.val • x = x) :
    IsCyclic (liftGroup K) := by
  apply cyclic_of_fixed_pure (U.subtype.comp (fSU.comp (liftGroup K).subtype)) _
    (sphere_ne x) (star_eq_neg.mpr x.property.1)
  · intro a
    exact ((fixed_iff (fSU a.val) x).mp (hx ⟨su2ToSO3 a.val,a.property⟩)).symm
  · exact fun _ _ h => Subtype.ext (SU2_equiv_U.injective (Subtype.ext h))

/-- 非巡回の場合は3軌道。安定化群の位数は重複も含めて記録する。 -/
def ThreeOrbitData (K : Subgroup (SO 3)) : Prop :=
  ∃ e : Fin 3 ≃ Orbits K, Signature (Nat.card K)
    (indexOfAxis K (e 0)) (indexOfAxis K (e 1)) (indexOfAxis K (e 2))

-- 有限回転群を、全逆像も巡回群となる場合と極が3軌道をなす4種類の場合に分ける。
theorem five_types :
    (IsCyclic K ∧ IsCyclic (liftGroup K)) ∨ ThreeOrbitData K := by
  by_cases h : 1 < Nat.card K
  · rcases orbit_count K h with h2 | h3
    · obtain ⟨x,hx⟩ := two_orbits K h2
      have hc := cyclic_lift_of_fixed K x hx
      left
      refine ⟨?_,hc⟩
      have hi : IsCyclic (liftGroup K).Gbar :=
        isCyclic_of_surjective _ (su2ToSO3.subgroupMap_surjective (liftGroup K))
      rwa [image_lift] at hi
    · exact .inr (three_orbits K h3)
  · have : Subsingleton K := (Nat.card_eq_one_iff_unique.mp
      (by have := Nat.card_pos (α := K); omega)).1
    have hx : ∀ g : K, g.val • (⟨qi, rfl, by norm_num [qi, Quaternion.normSq_def]⟩ : Sphere) =
        (⟨qi, rfl, by norm_num [qi, Quaternion.normSq_def]⟩ : Sphere) := by
      intro g
      rw [Subsingleton.elim g 1]
      exact one_smul (SO 3) _
    exact .inl ⟨inferInstance, cyclic_lift_of_fixed K _ hx⟩

end
