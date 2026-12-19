import SL3.Section3_7.Review

/-! §3.7. (E)–(L) の8個の行列群がすべて原始的であること。 -/
open Matrix Subgroup
noncomputable section

-- 対角成分が相異なる対角行列を含み、各座標直線を動かす元がある有限群は既約である。
theorem sl3DistinctDiagonal {K : Subgroup SL3C} [Finite K] {x : SL3C} {d : Vec3C}
    (hx : x ∈ K) (diag : x.val = diagonal d) (inj : Function.Injective d)
    (moves : ∀ i : Fin 3, ∃ g ∈ K, ∃ j ≠ i, g.val j i ≠ 0) : ¬ sl3Reducible K := by
  intro h
  obtain ⟨v,ne,hv⟩ := sl3Eigenvector_of_reducible K h
  obtain ⟨a,e⟩ := hv x hx
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! n
    exact ne (funext n)
  have coord (j : Fin 3) (nj : v j ≠ 0) : d j = a := by
    apply mul_right_cancel₀ nj
    simpa [diag,mulVec,diagonal_dotProduct] using congrFun e j
  have zero (j : Fin 3) (nj : j ≠ i) : v j = 0 := by
    by_contra hm
    exact nj (inj ((coord j hm).trans (coord i hi).symm))
  obtain ⟨g,hg,j,nj,m⟩ := moves i
  obtain ⟨b,u⟩ := hv g hg
  have f := congrFun u j
  change ∑ k, g.val j k * v k = b*v j at f
  rw [Finset.sum_eq_single i,zero j nj,mul_zero] at f
  · exact mul_ne_zero m hi f
  · intro k _ hk; rw [zero k hk,mul_zero]
  · simp

-- 位数が 6 より大きい既約な有限単純群は原始的である。
theorem sl3SimplePrimitive {K : Subgroup SL3C} [Finite K] [IsSimpleGroup K]
    (big : 6 < Nat.card K) (h : ¬ sl3Reducible K) : sl3Primitive K := by
  refine ⟨h,fun s => ?_⟩
  obtain ⟨b,ρ,r⟩ := sl3LineAction K s
  obtain ⟨g,hg⟩ := sl3HasCycle ρ (sl3NoFixedLine h b ρ r)
  rcases Subgroup.Normal.eq_bot_or_eq_top ρ.ker with bot|top
  · have c := Nat.card_le_card_of_injective _ (ρ.ker_eq_bot_iff.mp bot)
    have d : Nat.card Perm3C = 6 := by
      rw [Nat.card_perm,Nat.card_fin]; decide
    omega
  · have m : g ∈ ρ.ker := by rw [top]; trivial
    rw [MonoidHom.mem_ker,hg] at m
    exact (by decide : sl3Tau ≠ 1) m

-- H が原始群であることを示す。
theorem sl3H_primitive : sl3Primitive sl3H := by
  have := sl3FiniteCard sl3H_card (by decide)
  have := sl3H_simple
  apply sl3SimplePrimitive (by rw [sl3H_card]; decide)
  apply sl3DistinctDiagonal (K := sl3H) (x := sl3H1) (subset_closure (by simp)) sl3Hdiag sl3Hinj
  intro i
  refine ⟨sl3H3,subset_closure (by simp),?_⟩
  fin_cases i
  · exact ⟨1,by decide,by norm_num [sl3H3,sl3Golden]⟩
  · exact ⟨0,by decide,by norm_num [sl3H3,sl3Golden]⟩
  · exact ⟨0,by decide,by norm_num [sl3H3,sl3Golden]⟩

-- I が原始群であることを示す。
theorem sl3I_primitive : sl3Primitive sl3I := by
  have := sl3FiniteCard sl3I_card (by decide)
  have := sl3I_simple
  apply sl3SimplePrimitive (by rw [sl3I_card]; decide)
  apply sl3DistinctDiagonal (K := sl3I) (x := sl3I1) (subset_closure (by simp)) sl3Idiag sl3Iinj
  intro i
  refine ⟨sl3T,subset_closure (by simp),sl3Tau i,?_,?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> exact one_ne_zero

-- 原始部分群を含む群は原始的である。
theorem sl3Primitive_mono {H G : Subgroup SL3C} (le : H ≤ G) (h : sl3Primitive H) :
    sl3Primitive G := by
  constructor
  · rintro ⟨W,hb,ht,k⟩
    exact h.1 ⟨W,hb,ht,fun g hg => k g (le hg)⟩
  · rintro ⟨b,k⟩
    exact h.2 ⟨b,fun g hg => k g (le hg)⟩

-- 例外群 E、F、G、H、I、J、K、L がすべて原始的であることを示す。
theorem sl3ExceptionalPrimitive :
    sl3Primitive sl3E ∧ sl3Primitive sl3F ∧ sl3Primitive sl3G ∧ sl3Primitive sl3H ∧
    sl3Primitive sl3I ∧ sl3Primitive sl3J ∧ sl3Primitive sl3K ∧ sl3Primitive sl3L :=
  ⟨sl3E_primitive, sl3Primitive_mono sl3HessianChain.2.2.1 sl3E_primitive,
    sl3Primitive_mono sl3EG sl3E_primitive, sl3H_primitive, sl3I_primitive,
    sl3Primitive_mono le_sup_left sl3H_primitive, sl3Primitive_mono le_sup_left sl3I_primitive,
    sl3Primitive_mono le_sup_left sl3H_primitive⟩

end
