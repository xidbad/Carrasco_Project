import SL3.Section3_3.MonomialDerived
import SL3.Section3_3.TriangleLift
import SL3.Section3_3.Triangles

/-! §§3.3, 3.6. 注意30の例外となる対角部分は A′ に限られる。
正規部分群の交換子に補題31を適用し、4個の三角形を持つ C′ を復元する。 -/
open Subgroup Matrix
open scoped commutatorElement
noncomputable section

-- 交換子が中心に入るとき、T と d の積の順序を Z の冪を補って入れ替える。
theorem sl3CentralFlip {K : Subgroup SL3C} (h : ⁅K,K⁆ ≤ sl3Center)
    {d : SL3C} (ht : sl3T ∈ K) (hd : d ∈ K) :
    ∃ i < 3, sl3T*d = sl3Z^i*d*sl3T := by
  have m := h (commutator_mem_commutator ht hd)
  rw [sl3CenterGen] at m
  obtain ⟨i,hi,e⟩ := sl3PowerRange sl3RelZ3 sl3Z_ne m
  refine ⟨i,hi,?_⟩
  rw [e,commutatorElement_def,inv_mul_cancel_right,inv_mul_cancel_right]

-- T とスカラー倍を除いて可換な対角行列は A′ に入る。
theorem sl3DiagonalA' {d : SL3C} (diag : ∃ x y z : ℂ, d.val = !![x,0,0;0,y,0;0,0,z])
    {i : ℕ} (flip : sl3T*d = sl3Z^i*d*sl3T) : d ∈ sl3A' := by
  have s : Commute d sl3S := by
    obtain ⟨x,y,z,e⟩ := diag
    apply Subtype.ext
    change d.val * sl3S.val = sl3S.val * d.val
    rw [e]
    ext j k
    fin_cases j <;> fin_cases k <;> simp [sl3S,Matrix.mul_apply,Fin.sum_univ_succ,mul_comm]
  have st : sl3T*sl3S^i = sl3Z^i*sl3S^i*sl3T := by
    have r : MulAut.conj sl3T sl3S = sl3Z*sl3S := by
      rw [MulAut.conj_apply,sl3RelTS,mul_inv_cancel_right]
    have c : Commute sl3Z sl3S := (mem_center_iff.mp sl3Z_center _).symm
    rw [← c.mul_pow,← r,← map_pow,MulAut.conj_apply,inv_mul_cancel_right]
  have z : d*(sl3S^i)⁻¹ ∈ sl3Center := by
    apply sl3STScalar (s.mul_left ((Commute.refl sl3S).pow_left i).inv_left).eq
    apply mul_right_cancel (b := sl3S^i)
    rw [mul_assoc _ sl3T,st,← mul_assoc _ _ sl3T,← mul_assoc _ (sl3Z^i),
      mem_center_iff.mp (sl3Center.pow_mem sl3Z_center i),mul_assoc _ _ (sl3S^i),
      inv_mul_cancel_right,mul_assoc sl3T,inv_mul_cancel_right,flip]
  have le : sl3Center ≤ sl3A' := by
    rw [sl3CenterGen]; exact zpowers_le.mpr (subset_closure (by simp))
  exact (sl3A'.mul_mem_cancel_right (sl3A'.inv_mem (sl3A'.pow_mem
    (subset_closure (by simp : sl3S ∈ ({sl3Z,sl3S} : Set SL3C))) i))).mp (le z)

-- 係数付き交換行列 Q は T とスカラー倍を除いても可換にならない。
theorem sl3NoQFlip {a b c : ℂ} {h : a*b*c = -1} {i : ℕ}
    (eq : sl3T*sl3Q a b c h = sl3Z^i*sl3Q a b c h*sl3T) : False := by
  have z : sl3Z^i ∈ sl3Center := sl3Center.pow_mem sl3Z_center _
  obtain ⟨j,_,d⟩ := (sl3Example45 _).mp z
  have u := congrArg (fun x : SL3C => x.val 0 2) eq
  simp only [SpecialLinearGroup.coe_mul,← d] at u
  simp [sl3Q,sl3T,scalar,Matrix.mul_apply,Fin.sum_univ_succ,diagonal] at u
  rw [u] at h
  norm_num at h

-- C′ の非可換部分群は C′ 全体に等しい。
theorem sl3NonabelianC {K : Subgroup SL3C} (le : K ≤ sl3C') (ne : ⁅K,K⁆ ≠ ⊥) :
    K = sl3C' := by
  have := sl3FiniteCard sl3C_card (by decide)
  have ab (c : ∀ a b : K, a*b = b*a) : False := by
    apply ne
    apply commutator_eq_bot_iff_le_centralizer.mpr
    intro a ha
    exact mem_centralizer_iff.mpr (fun b hb => congrArg Subtype.val (c ⟨b,hb⟩ ⟨a,ha⟩))
  have d := card_dvd_of_le le
  rw [sl3C_card,show 27 = 3^3 by decide,Nat.dvd_prime_pow Nat.prime_three] at d
  obtain ⟨i,hi,h⟩ := d
  interval_cases i
  · have : Subsingleton K := (Nat.card_eq_one_iff_unique.mp h).1
    exact (ab (fun _ _ => Subsingleton.elim _ _)).elim
  · have : IsCyclic K := isCyclic_of_prime_card (p := 3) h
    exact (ab (fun a b => IsCyclic.commGroup.mul_comm a b)).elim
  · have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) h
    exact (ab (fun a b => mul_comm' a b)).elim
  · exact Subgroup.eq_of_le_of_card_ge le (by rw [h,sl3C_card]; decide)

-- 非自明な交換子部分群が中心に入る非原始群を C′ に共役で移す。
theorem sl3FourTriangleCore {K : Subgroup SL3C} (hi : sl3Imprimitive K)
    (z : ⁅K,K⁆ ≤ sl3Center) (ne : ⁅K,K⁆ ≠ ⊥) : ∃ P, sl3Conjugate K P = sl3C' := by
  obtain ⟨P,h⟩ := sl3ImprimitiveClassification K hi
  let B := sl3Conjugate K P
  have e : sl3Conjugate ⁅K,K⁆ P = ⁅B,B⁆ := Subgroup.map_commutator _ _ _
  have nz : ⁅B,B⁆ ≠ ⊥ := by
    rw [← e]
    exact mt (Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj P).injective).mp ne
  have c : ⁅B,B⁆ ≤ sl3Center := by
    rw [← e]
    rintro _ ⟨g,hg,rfl⟩
    change P*g*P⁻¹ ∈ sl3Center
    rw [mem_center_iff.mp (z hg),mul_inv_cancel_right]; exact z hg
  refine ⟨P,sl3NonabelianC ?_ nz⟩
  rcases h with ⟨A,d,gen⟩|⟨A,_,a,b,w,det,gen⟩
  · have t : sl3T ∈ B := by unfold B; rw [gen]; exact subset_closure (by simp)
    have le : A ≤ B := by
      unfold B; rw [gen]; exact fun g hg => subset_closure (by simp [hg])
    rw [gen]
    apply (Subgroup.closure_le _).mpr
    simp only [Set.insert_subset_iff]
    refine ⟨sl3T_mem,fun g hg => ?_⟩
    obtain ⟨i,_,flip⟩ := sl3CentralFlip c t (le hg)
    have ac : sl3A' ≤ sl3C' := by rw [sl3C_gen]; exact le_sup_left
    exact ac (sl3DiagonalA' (d _ hg) flip)
  · have t : sl3T ∈ B := by unfold B; rw [gen]; exact subset_closure (by simp)
    have q : sl3Q a b w det ∈ B := by unfold B; rw [gen]; exact subset_closure (by simp)
    obtain ⟨_,_,bad⟩ := sl3CentralFlip c t q
    exact (sl3NoQFlip bad).elim

-- P による共役に続く Q による共役は QP による共役に等しい。
theorem sl3Conjugate_mul (G : Subgroup SL3C) (P Q : SL3C) :
    sl3Conjugate (sl3Conjugate G P) Q = sl3Conjugate G (Q*P) := by
  unfold sl3Conjugate
  rw [Subgroup.map_map]
  apply congrArg (fun f : SL3C →* SL3C => G.map f)
  apply MonoidHom.ext
  intro g
  simp [mul_assoc]

/-- §3.3. 原始群が既約非原始な正規部分群を持つときの分類。 -/
theorem sl3Section33 {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G)
    (m : sl3HasNormal G sl3Imprimitive) :
    sl3UpToBasis G (fun K => K = sl3E ∨ K = sl3F ∨ K = sl3G) := by
  obtain ⟨K,le,n,hi,z,ne⟩ := sl3MonomialCore hp m
  obtain ⟨P,e⟩ := sl3FourTriangleCore hi z ne
  have lo : sl3C' ≤ sl3Conjugate G P := e ▸ (show sl3Conjugate K P ≤ sl3Conjugate G P
    from Subgroup.map_mono le)
  have up : sl3Conjugate G P ≤ sl3G := by
    rw [← sl3HessianNormalizer]
    unfold sl3CN
    rw [← e]
    unfold sl3Conjugate
    rw [← Subgroup.map_normalizer_eq_of_bijective _ (MulAut.conj P).bijective]
    exact Subgroup.map_mono n
  have nl : ¬ sl3LineSystem (sl3Conjugate G P) := by
    intro h
    have u := sl3Conjugate_lines h P⁻¹
    rw [sl3Conjugate_cancel] at u
    exact hp.2 u
  obtain ⟨Q,t⟩ := sl3HessianInterval lo up nl
  exact ⟨Q*P,by rwa [← sl3Conjugate_mul]⟩

end
