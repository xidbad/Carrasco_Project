import SL3.Section3_1.BlockMatrices

/-! §3.1.2 pp.35–36　4系列の位数。 -/
open Matrix MatrixGroups Subgroup Complex
noncomputable section

theorem sl3BlockEq {H K : Subgroup SL3BlockGL}
    (e : ∀ L : Subgroup SL3BlockGL, H ≤ L ↔ K ≤ L) : H = K :=
  le_antisymm ((e K).mpr le_rfl) ((e H).mp le_rfl)

theorem sl3OrdinaryBlock {K : Subgroup SL(2, ℂ)} {m d : ℕ} {f : SL3BlockFamily}
    (hm : 0 < m) (hd : 0 < d) (c : Nat.card K = d) (hj : j ∈ K)
    (e : Subgroup.closure (sl3BlockGenerators f) = K.map sl3Lift2 ⊔ zpowers (sl3Scalar2 (2*m))) :
    Nat.card (sl3BlockGroup f) = m*d := by
  have : Finite K := sl3FiniteCard c hd
  rw [← Nat.card_congr (sl3BlockEquiv f).toEquiv, ← c]
  apply sl3BlockExtension hm 1
  · simpa using e
  · intro b hb; simpa using hb
  · simp
  · rw [← j_sq]; exact K.mul_mem hj hj

theorem sl3DihedralBlockOrder (n q : ℕ) (hq : 1 < q) (lt : q < n) (cop : n.Coprime q) :
    Nat.card (sl3BlockGroup (.dihedral n q hq lt cop)) = 4*(n-q)*q := by
  let m := n-q
  have hm : 0 < m := Nat.sub_pos_of_lt lt
  by_cases h : m % 2 = 0
  · have c : Nat.card (zpowers (A q)) = 2*q := by
      rw [Nat.card_zpowers,A,orderOf_M _ (by omega)]
    have : Finite (zpowers (A q)) := sl3FiniteCard c (by omega)
    rw [← Nat.card_congr (sl3BlockEquiv _).toEquiv,
      show 4*(n-q)*q = (2*m)*(2*q) by unfold m; ring,← c]
    apply sl3BlockExtension (by omega) j
    · apply sl3BlockEq
      intro L
      simp only [sl3BlockGenerators, show (n-q)%2 = 0 from h, ite_true, sl3BlockA, sl3BlockJ,
        show 4*(n-q) = 2*(2*m) by unfold m; ring, sup_le_iff,Subgroup.map_le_iff_le_comap,
        zpowers_le,mem_comap,closure_le,Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
      rw [show sl3Scalar2 (2*(2*m)) * sl3Lift2 j = _ from GeneralLinearGroup.scalar_commute _ _]
      rfl
    · rintro b ⟨k,rfl⟩
      rw [h₁,mul_inv_cancel_right]
      exact ⟨-k,rfl⟩
    · rw [pow_mul,sq,h₂ q (by omega)]
      exact Subgroup.pow_mem _ (Subgroup.pow_mem _ (mem_zpowers _) _) _
    · rw [← j_sq,h₂ q (by omega)]
      exact Subgroup.pow_mem _ (mem_zpowers _) _
  · rw [show 4*(n-q)*q = m*(4*q) by unfold m; ring]
    apply sl3OrdinaryBlock (K := BD4n_subgroup q) hm (by omega)
      (binary_dihedral_order q (by omega)) (subset_closure (by simp))
    apply sl3BlockEq
    intro L
    simp only [sl3BlockGenerators,(show (n-q)%2 ≠ 0 from h),ite_false,sl3BlockA,sl3BlockJ,
      BD4n_subgroup,sup_le_iff,Subgroup.map_le_iff_le_comap,closure_le,Set.insert_subset_iff,
      Set.singleton_subset_iff,SetLike.mem_coe,mem_comap,zpowers_le,m,and_assoc]

theorem sl3IcosaBlockOrder (m : ℕ) (cop : m.Coprime 30) :
    Nat.card (sl3BlockGroup (.icosahedral m cop)) = 120*m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; contradiction)
  have c : Nat.card BI120_subgroup = 120 := by
    rw [← BI120_matrices,Subgroup.card_map_of_injective BD4n_faithful,BI120_cardinality]
  rw [Nat.mul_comm]
  apply sl3OrdinaryBlock hm (by decide) c (subset_closure (by simp))
  apply sl3BlockEq
  intro L
  simp only [sl3BlockGenerators,sl3BlockJ,sl3BlockD,sl3BlockE,BI120_subgroup,sup_le_iff,
    Subgroup.map_le_iff_le_comap,closure_le,Set.insert_subset_iff,Set.singleton_subset_iff,
    SetLike.mem_coe,mem_comap,zpowers_le,and_assoc]

theorem sl3BlockTwist (L : Subgroup SL3BlockGL)
    (hi : sl3Lift2 i ∈ L) (hj : sl3Lift2 j ∈ L) (s : SL3BlockGL) :
    sl3Tetra2 * s ∈ L ↔ sl3Lift2 B⁻¹ * s ∈ L := by
  have h : sl3Lift2 (i*j) ∈ L := by rw [map_mul]; exact L.mul_mem hi hj
  rw [show sl3Tetra2 = sl3Lift2 (i*j) * sl3Lift2 B⁻¹ by
    rw [← sl3BlockT,map_inv,mul_inv_cancel_right],mul_assoc,L.mul_mem_cancel_left h]

theorem sl3BlockTMem (L : Subgroup SL3BlockGL)
    (hi : sl3Lift2 i ∈ L) (hj : sl3Lift2 j ∈ L) :
    sl3Tetra2 ∈ L ↔ sl3Lift2 B ∈ L := by
  simpa using sl3BlockTwist L hi hj 1

theorem sl3OctaBlockOrder (m : ℕ) (cop : m.Coprime 6) :
    Nat.card (sl3BlockGroup (.octahedral m cop)) = 48*m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; contradiction)
  rw [Nat.mul_comm]
  apply sl3OrdinaryBlock (K := BO48_subgroup) hm (by decide) binary_octahedral_order
    (subset_closure (by simp))
  apply sl3BlockEq
  intro L
  simp only [sl3BlockGenerators,sl3BlockJ,sl3BlockC,BO48_subgroup,sup_le_iff,
    Subgroup.map_le_iff_le_comap,closure_le,Set.insert_subset_iff,Set.singleton_subset_iff,
    SetLike.mem_coe,mem_comap,zpowers_le]
  have e (hc : sl3Lift2 C ∈ L) (hj : sl3Lift2 j ∈ L) :=
    sl3BlockTMem L (by rw [← C_sq,map_mul]; exact L.mul_mem hc hc) hj
  exact ⟨fun ⟨c,j,t,s⟩ => ⟨⟨j,(e c j).mp t,c⟩,s⟩,
    fun ⟨⟨j,b,c⟩,s⟩ => ⟨c,j,(e c j).mpr b,s⟩⟩

theorem sl3TetraBlockOrder (m : ℕ) (odd : Odd m) :
    Nat.card (sl3BlockGroup (.tetrahedral m odd)) = 24*m := by
  have hm : 0 < m := by obtain ⟨k,h⟩ := odd; omega
  by_cases h : m % 6 = 3
  · have c : Nat.card Q = 8 := by
      change Nat.card (Q : Set SL(2, ℂ)) = 8
      rw [Nat.card_coe_set_eq,Q_eq,Q8_card]
    have : Finite Q := sl3FiniteCard c (by decide)
    rw [← Nat.card_congr (sl3BlockEquiv _).toEquiv,
      show 24*m = (3*m)*8 by ring, ← c]
    apply sl3BlockExtension (by omega) B⁻¹
    · apply sl3BlockEq
      intro L
      simp only [sl3BlockGenerators,h,ite_true,sl3BlockI,sl3BlockJ,Q,sup_le_iff,
        Subgroup.map_le_iff_le_comap,closure_le,Set.insert_subset_iff,Set.singleton_subset_iff,
        SetLike.mem_coe,mem_comap,zpowers_le,show 6*m = 2*(3*m) by ring]
      exact ⟨fun ⟨u,v,t⟩ => ⟨⟨u,v⟩,(sl3BlockTwist L u v _).mp t⟩,
        fun ⟨⟨u,v⟩,t⟩ => ⟨u,v,(sl3BlockTwist L u v _).mpr t⟩⟩
    · intro b hb
      have hn : B ∈ normalizer (Q : Set SL(2, ℂ)) := by
        have : Finite (Subgroup.closure ({i,j} : Set SL(2, ℂ))) := ‹Finite Q›
        apply sl3NormalizesClosure
        intro x hx
        obtain ⟨y,hy,e⟩ := B_normalizes (subset_closure hx)
        rw [e,mul_inv_cancel_right]
        exact hy
      exact (mem_normalizer_iff.mp (Subgroup.inv_mem _ hn) b).mp hb
    · rw [pow_mul,_root_.inv_pow,pow_succ,sq]
      exact Q.pow_mem (Q.inv_mem B_cube_mem) _
    · rw [← B_cube]; exact B_cube_mem
  · rw [Nat.mul_comm]
    apply sl3OrdinaryBlock (K := BT24_subgroup) hm (by decide) binary_tetrahedral_order
      (subset_closure (by simp))
    apply sl3BlockEq
    intro L
    simp only [sl3BlockGenerators,h,ite_false,sl3BlockI,sl3BlockJ,BT24_subgroup,sup_le_iff,
      Subgroup.map_le_iff_le_comap,closure_le,Set.insert_subset_iff,Set.singleton_subset_iff,
      SetLike.mem_coe,mem_comap,zpowers_le]
    exact ⟨fun ⟨u,v,t,s⟩ => ⟨⟨u,v,(sl3BlockTMem L u v).mp t⟩,s⟩,
      fun ⟨⟨u,v,b⟩,s⟩ => ⟨u,v,(sl3BlockTMem L u v).mpr b,s⟩⟩

theorem sl3BlockSize (f : SL3BlockFamily) :
    0 < Nat.card (sl3BlockGroup f) ∧ 4 ∣ Nat.card (sl3BlockGroup f) := by
  cases f with
  | dihedral n q h lt cop =>
    rw [sl3DihedralBlockOrder]
    exact ⟨by have := Nat.sub_pos_of_lt lt; positivity, ⟨(n-q)*q,by ring⟩⟩
  | tetrahedral m odd =>
    rw [sl3TetraBlockOrder]
    obtain ⟨k,h⟩ := odd
    omega
  | octahedral m cop =>
    rw [sl3OctaBlockOrder]
    have : m ≠ 0 := by rintro rfl; contradiction
    omega
  | icosahedral m cop =>
    rw [sl3IcosaBlockOrder]
    have : m ≠ 0 := by rintro rfl; contradiction
    omega

instance sl3BlockFinite (f : SL3BlockFamily) : Finite (sl3BlockGroup f) :=
  (Nat.card_pos_iff.mp (sl3BlockSize f).1).2

theorem sl3BlockFamilyB (f : SL3BlockFamily) : sl3TypeB (sl3BlockGroup f) :=
  sl3BlockGroup_typeB f

end
