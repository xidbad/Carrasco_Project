import SL3.Section3_6.HessianNormal
import SL3.Section3_6.ValentinerNormalizer

/-! §3.6. 正規部分群を標準形にする基底変換を群全体に施す。 -/
open Subgroup
noncomputable section

-- 共役後の群は正規部分群の共役像を含み、その正規化群に含まれる。
theorem sl3NormalBounds {G : Subgroup SL3C} (N : Subgroup G) [N.Normal] (P : SL3C) :
    sl3Conjugate (N.map G.subtype) P ≤ sl3Conjugate G P ∧
    sl3Conjugate G P ≤ normalizer (sl3Conjugate (N.map G.subtype) P : Set SL3C) := by
  have nor : G ≤ normalizer (N.map G.subtype : Set SL3C) := by
    apply le_normalizer_iff.mpr
    rintro g hg _ ⟨k,hk,rfl⟩
    exact ⟨_,(inferInstance : N.Normal).conj_mem _ hk ⟨g,hg⟩,rfl⟩
  refine ⟨Subgroup.map_mono (map_subtype_le N),?_⟩
  unfold sl3Conjugate
  rw [← Subgroup.map_normalizer_eq_of_bijective _ (MulAut.conj P).bijective]
  exact Subgroup.map_mono nor

-- Z を含まない H とそれに中心を加えた群の間に真の中間群は存在しない。
theorem sl3CentralInterval {G H : Subgroup SL3C} (hz : sl3Z ∉ H)
    (lo : H ≤ G) (hi : G ≤ H ⊔ sl3Center) : G = H ∨ G = H ⊔ sl3Center := by
  by_cases h : G ≤ H
  · exact .inl (le_antisymm h lo)
  obtain ⟨g,hg,ng⟩ := Set.not_subset.mp h
  obtain ⟨i,hi',k,hk,e⟩ := (sl3AdjoinCenter _ hz).2.2 _ (hi hg)
  have m : sl3Z^i ∈ G := (G.mul_mem_cancel_left (lo hk)).mp (e ▸ hg)
  have z : sl3Z ∈ G := by
    interval_cases i
    · rw [pow_zero,mul_one] at e; exact (ng (e.symm ▸ hk)).elim
    · rwa [pow_one] at m
    · have u := G.pow_mem m 2
      rwa [← pow_mul,show 2*2 = 3+1 by decide,pow_succ,sl3RelZ3,one_mul] at u
  exact .inr (le_antisymm hi (sup_le lo (by rw [sl3CenterGen]; exact zpowers_le.mpr z)))

-- 同じ共役で部分群と全体の像が一致すれば、もとの部分群は全体に等しい。
theorem sl3ConjugateTop {G : Subgroup SL3C} (N : Subgroup G) (P : SL3C)
    (eq : sl3Conjugate (N.map G.subtype) P = sl3Conjugate G P) : N = ⊤ := by
  have e := congrArg (fun K => sl3Conjugate K P⁻¹) eq
  simp only [sl3Conjugate_cancel] at e
  apply Subgroup.map_subtype_inj.mp
  rw [e,Subgroup.map_top,Subgroup.range_subtype]

-- 真の正規部分群が共役で H または I に移るなら、同じ共役で全体は J または K に移る。
theorem sl3NormalHI {G : Subgroup SL3C} (N : Subgroup G) [N.Normal] (ht : N ≠ ⊤) (P : SL3C)
    (m : sl3Conjugate (N.map G.subtype) P = sl3H ∨
      sl3Conjugate (N.map G.subtype) P = sl3I) :
    sl3Conjugate G P = sl3J ∨ sl3Conjugate G P = sl3K := by
  obtain ⟨lo,hi⟩ := sl3NormalBounds N P
  have ne := mt (sl3ConjugateTop N P) ht
  rcases m with e|e <;> rw [e] at lo hi ne
  · exact .inl ((sl3CentralInterval sl3Z_not_H lo (hi.trans sl3HNormalizer)).resolve_left (Ne.symm ne))
  · exact .inr ((sl3CentralInterval sl3Z_not_I lo (hi.trans sl3INormalizer)).resolve_left (Ne.symm ne))

-- J、K、L のいずれかに共役な正規部分群は群全体に一致する。
theorem sl3NoNormalJKL {G : Subgroup SL3C} (N : Subgroup G) [N.Normal] (P : SL3C)
    (m : sl3Conjugate (N.map G.subtype) P = sl3J ∨
      sl3Conjugate (N.map G.subtype) P = sl3K ∨
      sl3Conjugate (N.map G.subtype) P = sl3L) : N = ⊤ := by
  obtain ⟨lo,hi⟩ := sl3NormalBounds N P
  have eq : sl3Conjugate (N.map G.subtype) P = sl3Conjugate G P := by
    apply le_antisymm lo
    rcases m with e|e|e <;> rw [e] at hi ⊢
    · rwa [sl3JNormalizer] at hi
    · rwa [sl3KNormalizer] at hi
    · rwa [sl3LNormalizer] at hi
  exact sl3ConjugateTop N P eq

end
