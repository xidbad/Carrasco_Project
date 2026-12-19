import SL3.Section3_5.ColeCounting

/-! §3.5 p.50　Cole の結果から引用された位数8の基本アーベル部分群の存在。 -/
open Subgroup
noncomputable section

variable {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]

-- 216 + 224 個の元は位数が2の冪ではない。残る64個に
-- 位数4の元の共役類、その二乗、単位元をすべて収めることはできない。
theorem sl3ColeNoFour (c : Nat.card Γ = 504) {x : Γ} (o : orderOf x = 4) : False := by
  let A := {g : Γ | orderOf g = 7}
  let B := {g : Γ | (g^64)^9 = 1 ∧ g^64 ≠ 1}
  let D := {g : Γ | g^8 = 1}
  have a : 216 ≤ A.ncard := sl3ColeCount7 c
  have b : 224 ≤ B.ncard := sl3ColeCount3 c
  have ab : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro g (hg : orderOf g = 7) h
    have d := orderOf_dvd_of_pow_eq_one (show g^(64*9) = 1 by rw [pow_mul]; exact h.1)
    rw [hg] at d; contradiction
  have u : Disjoint (A ∪ B) D := by
    apply Set.disjoint_left.mpr
    rintro g (h|h) (k : g^8 = 1)
    · have d := orderOf_dvd_of_pow_eq_one k
      rw [show orderOf g = 7 from h] at d; contradiction
    · exact h.2 (by rw [show 64=8*8 by decide,pow_mul,k,one_pow])
  have size := Set.ncard_le_ncard (Set.subset_univ ((A ∪ B) ∪ D))
  rw [Set.ncard_union_eq u,Set.ncard_union_eq ab,Set.ncard_univ,c] at size
  have m (y : Γ) (hy : y ∈ conjugatesOf x) : orderOf y = 4 := by
    obtain ⟨g,rfl⟩ := isConj_iff.mp hy
    exact (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x).trans o
  have t : orderOf (x^2) = 2 := by rw [orderOf_pow' _ (by decide : 2 ≠ 0),o]; decide
  have s : insert 1 (insert (x^2) (conjugatesOf x)) ⊆ D := by
    rintro y (rfl|rfl|hy)
    · exact one_pow _
    · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [t]; decide)
    · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [m y hy]; decide)
  have v := Set.ncard_le_ncard s
  have ne : x^2 ∉ conjugatesOf x := fun e => (by decide : 2 ≠ 4) (t.symm.trans (m _ e))
  have n : (1 : Γ) ∉ insert (x^2) (conjugatesOf x) := by
    rintro (h|h)
    · rw [← h,orderOf_one] at t; contradiction
    · have z := m _ h; rw [orderOf_one] at z; contradiction
  rw [Set.ncard_insert_of_notMem n,Set.ncard_insert_of_notMem ne,← index_centralizer_eq_ncard] at v
  have high := Nat.mul_le_mul_left (centralizer ({x} : Set Γ)).index (sl3ColeC4 c o)
  rw [Subgroup.index_mul_card,c] at high
  omega

theorem sl3ColeEight (c : Nat.card Γ = 504) (P : Sylow 2 Γ) :
    Nat.card P.toSubgroup = 8 ∧ ∀ g ∈ P.toSubgroup, g^2 = 1 := by
  have s : Nat.card P.toSubgroup = 8 := sl3ColeCard (k:=3) P (by rw [c]; decide) (by rw [c]; decide)
  refine ⟨s,fun g hg => ?_⟩
  have d := P.toSubgroup.orderOf_dvd_natCard hg
  rw [s] at d
  obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow Nat.prime_two (m:=3)).mp d
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [e]
  interval_cases k
  · decide
  · decide
  · exact (sl3ColeNoFour c e).elim
  · exact (sl3ColeNoFour c (x:=g^2) (by rw [orderOf_pow' _ (by decide : 2 ≠ 0),e]; decide)).elim

theorem sl3Cole (c : Nat.card Γ = 504) : ¬ sl3NoEight Γ := by
  let P : Sylow 2 Γ := Classical.arbitrary _
  exact fun h => h _ (sl3ColeEight c P).1 (sl3ColeEight c P).2

end
