import SL3.Section3_3.HessianNormalizer

/-! §3.3. C′, D′ と4個の三角形の置換に対応する部分群。 -/
open Subgroup Matrix
noncomputable section

-- C′ は E に含まれる。
theorem sl3CE : sl3C' ≤ sl3E := sl3HessianChain.1.trans sl3HessianChain.2.1
-- C′ は F に含まれる。
theorem sl3CF : sl3C' ≤ sl3F := sl3CE.trans sl3HessianChain.2.2.1
-- C′ は G に含まれる。
theorem sl3CG : sl3C' ≤ sl3G := sl3CF.trans sl3HessianChain.2.2.2
-- D′ は F に含まれる。
theorem sl3DF : sl3D' ≤ sl3F := sl3HessianChain.2.1.trans sl3HessianChain.2.2.1
-- D′ は G に含まれる。
theorem sl3DG : sl3D' ≤ sl3G := sl3DF.trans sl3HessianChain.2.2.2
-- E は G に含まれる。
theorem sl3EG : sl3E ≤ sl3G := sl3HessianChain.2.2.1.trans sl3HessianChain.2.2.2
-- 生成元 U は G に属する。
theorem sl3U_mem : sl3U ∈ sl3G := subset_closure (by simp)
-- 生成元 V は E に属する。
theorem sl3V_mem : sl3V ∈ sl3E := subset_closure (by simp)
-- 生成元 P は F に属する。
theorem sl3P_mem : sl3P ∈ sl3F := subset_closure (by simp)
-- 符号付き交換行列 Q は D′ に属する。
theorem sl3Q_mem : sl3MinusSwap ∈ sl3D' := subset_closure (by simp)
-- 生成元 S は C′ に属する。
theorem sl3S_mem : sl3S ∈ sl3C' := subset_closure (by simp)
-- 生成元 T は C′ に属する。
theorem sl3T_mem : sl3T ∈ sl3C' := subset_closure (by simp)

-- 剰余類表示と追加した元の正規化条件から K が拡大群 H で正規であることを導く。
theorem sl3NormalStep {K H : Subgroup SL3C} {x : SL3C} {p : ℕ}
    (step : sl3Step K H x p) (n : x ∈ normalizer (K : Set SL3C)) :
    H ≤ normalizer (K : Set SL3C) := by
  intro g hg
  obtain ⟨i,_,k,hk,rfl⟩ := step.2.2 _ hg
  exact (normalizer _).mul_mem (le_normalizer hk) ((normalizer _).pow_mem n i)

-- E が F の正規部分群であることを示す。
theorem sl3E_normal_F : sl3F ≤ normalizer (sl3E : Set SL3C) := by
  have : Finite (Subgroup.closure ({sl3S,sl3T,sl3V} : Set SL3C)) := sl3FiniteCard sl3E_card (by decide)
  apply sl3NormalStep sl3EF
  apply sl3NormalizesClosure
  simp only [Set.forall_mem_insert,Set.forall_mem_singleton,sl3RelPS,sl3RelPT,sl3RelPV,
    mul_inv_cancel_right]
  have s := sl3CE sl3S_mem
  have t := sl3CE sl3T_mem
  have z := sl3E.pow_mem (sl3CE sl3Z_mem_C) 2
  exact ⟨sl3E.mul_mem (sl3E.pow_mem s 2) t,sl3E.mul_mem (sl3E.mul_mem z s) t,
    sl3E.mul_mem (sl3E.mul_mem (sl3E.mul_mem z t) (sl3HessianChain.2.1 sl3Q_mem)) sl3V_mem⟩

-- F が G の正規部分群であることを示す。
theorem sl3F_normal_G : sl3G ≤ normalizer (sl3F : Set SL3C) := by
  have : Finite (Subgroup.closure ({sl3S,sl3T,sl3V,sl3P} : Set SL3C)) :=
    sl3FiniteCard sl3F_card (by decide)
  apply sl3NormalStep sl3FG
  apply sl3NormalizesClosure
  simp only [Set.forall_mem_insert,Set.forall_mem_singleton,sl3RelUS,sl3RelUT,sl3RelUP,
    mul_inv_cancel_right]
  have s := sl3CF sl3S_mem
  have z := sl3F.pow_mem (sl3CF sl3Z_mem_C) 2
  exact ⟨s,sl3F.mul_mem (sl3F.pow_mem s 2) (sl3CF sl3T_mem),sl3P_mem,
    sl3F.mul_mem (sl3F.mul_mem (sl3F.mul_mem (sl3F.mul_mem z s) (sl3DF sl3Q_mem))
      (sl3HessianChain.2.2.1 sl3V_mem)) sl3P_mem⟩

-- U と Q の積を S² Q U に書き換える。
theorem sl3RelUQ : sl3U*sl3MinusSwap = sl3S^2*sl3MinusSwap*sl3U := by
  apply Subtype.ext
  simp only [sq,SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl3U,sl3S,sl3MinusSwap,sl3Q,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind [sl3Omega_cube]

-- D′ が G の正規部分群であることを示す。
theorem sl3D_normal_G : sl3G ≤ normalizer (sl3D' : Set SL3C) := by
  have : Finite (Subgroup.closure ({sl3S,sl3T,sl3MinusSwap} : Set SL3C)) :=
    sl3FiniteCard sl3D_card (by decide)
  have s := sl3HessianChain.1 sl3S_mem
  have t := sl3HessianChain.1 sl3T_mem
  apply (Subgroup.closure_le _).mpr
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  refine ⟨le_normalizer s,le_normalizer t,?_,?_⟩
  · apply sl3NormalizesClosure
    have e : sl3V*sl3MinusSwap*sl3V⁻¹ = sl3MinusSwap := by
      rw [← sl3V_sq,← pow_succ',pow_succ,mul_inv_cancel_right]
    simp only [Set.forall_mem_insert,Set.forall_mem_singleton,sl3RelVS,sl3RelVT,e,mul_inv_cancel_right]
    exact ⟨t,sl3D'.pow_mem s 2,sl3Q_mem⟩
  · apply sl3NormalizesClosure
    simp only [Set.forall_mem_insert,Set.forall_mem_singleton,sl3RelUS,sl3RelUT,sl3RelUQ,
      mul_inv_cancel_right]
    exact ⟨s,sl3D'.mul_mem (sl3D'.pow_mem s 2) t,sl3D'.mul_mem (sl3D'.pow_mem s 2) sl3Q_mem⟩

-- C′ ≤ K ≤ F で U が K を正規化するなら、U を加えると指数3の拡大になる。
theorem sl3U_step {K : Subgroup SL3C} (le : sl3C' ≤ K) (hi : K ≤ sl3F)
    (n : sl3U ∈ normalizer (K : Set SL3C)) : sl3Step K (K ⊔ zpowers sl3U) sl3U 3 :=
  sl3Extension rfl n (by rw [sl3RelU3]; exact K.pow_mem (le sl3Z_mem_C) 2)
    (fun h => sl3U_not_F (hi h))

-- G の全元が C′ を正規化することを示す。
theorem sl3C_normal_G : sl3G ≤ sl3CN := sl3HessianNormalizer.ge

-- C′ に U を加えて得る指数3の拡大を記述する。
theorem sl3CU : sl3Step sl3C' (sl3C' ⊔ zpowers sl3U) sl3U 3 :=
  sl3U_step le_rfl sl3CF (sl3C_normal_G sl3U_mem)

-- D′ に U を加えて得る指数3の拡大を記述する。
theorem sl3DU : sl3Step sl3D' (sl3D' ⊔ zpowers sl3U) sl3U 3 :=
  sl3U_step sl3HessianChain.1 sl3DF (sl3D_normal_G sl3U_mem)

end
