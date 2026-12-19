import SL3.Section3_3.TriangleFixed

/-! §§3.3.1–3. 位数2の置換の持ち上げから V と Q を得て、E, F, G に分ける。 -/
open Subgroup
noncomputable section

-- C′ を含む群に剰余類 D′V の元が一つあれば E 全体が含まれる。
theorem sl3LiftV {H : Subgroup SL3C} (lo : sl3C' ≤ H)
    {d : SL3C} (hd : d ∈ sl3D') (m : d*sl3V ∈ H) : sl3E ≤ H := by
  obtain ⟨i,hi,k,hk,rfl⟩ := sl3CD.2.2 _ hd
  rw [mul_assoc] at m
  have u := (H.mul_mem_cancel_left (lo hk)).mp m
  have v : sl3V ∈ H := by
    interval_cases i
    · rwa [pow_zero,one_mul] at u
    · rw [pow_one,← sl3V_sq,← pow_succ] at u
      have b := H.pow_mem u 3
      rwa [← pow_mul,show 3*3 = (2*2)*2+1 by decide,pow_succ,pow_mul,pow_mul,
        sl3V_sq,sl3RelQ2,one_pow,one_mul] at b
  apply (Subgroup.closure_le _).mpr
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨lo sl3S_mem,lo sl3T_mem,v⟩

-- F のうち D′ に属さない元を V、P、VP が代表する3剰余類に分ける。
theorem sl3Fcases {g : SL3C} (m : g ∈ sl3F) (n : g ∉ sl3D') :
    ∃ d ∈ sl3D', g = d*sl3V ∨ g = d*sl3P ∨ g = d*(sl3V*sl3P) := by
  obtain ⟨i,hi,e,he,rfl⟩ := sl3EF.2.2 _ m
  obtain ⟨j,hj,d,hd,rfl⟩ := sl3DE.2.2 _ he
  refine ⟨d,hd,?_⟩
  interval_cases i <;> interval_cases j <;> simp [mul_assoc,hd] at n ⊢

-- F との共通部分が D′ をはみ出せば、V の共役を取り出せる。
theorem sl3RotateV_of_not_le {H : Subgroup SL3C} (lo : sl3C' ≤ H)
    (notle : ¬ H ⊓ sl3F ≤ sl3D') :
    ∃ y ∈ sl3G, sl3E ≤ sl3Conjugate H y := by
  have step (y : SL3C) (my : y ∈ sl3G) (v : SL3C) (mv : v ∈ H) (d : SL3C)
      (md : d ∈ sl3D') (e : v = d*(y*sl3V*y⁻¹)) :
      sl3E ≤ sl3Conjugate H y⁻¹ := by
    have le : sl3C' ≤ sl3Conjugate H y⁻¹ := by
      intro k hk
      exact ⟨y*k*y⁻¹,lo ((mem_normalizer_iff.mp (sl3C_normal_G my) _).mp hk),
        by simp [mul_assoc]⟩
    apply sl3LiftV le ((mem_normalizer_iff.mp (sl3D_normal_G (sl3G.inv_mem my)) _).mp md)
    exact ⟨v,mv,by simp [e,mul_assoc]⟩
  obtain ⟨v,⟨mh,mf⟩,n⟩ := Set.not_subset.mp notle
  obtain ⟨d,hd,e|e|e⟩ := sl3Fcases mf n
  · exact ⟨1,one_mem _,by simpa using step 1 (one_mem _) _ mh _ hd (by simpa using e)⟩
  · exact ⟨_,sl3G.inv_mem sl3U_mem,step _ sl3U_mem _ mh _ hd e⟩
  let a := sl3Z^2*sl3S*sl3MinusSwap
  have ma : a ∈ sl3D' := sl3D'.mul_mem
    (sl3HessianChain.1 (sl3C'.mul_mem (sl3C'.pow_mem sl3Z_mem_C 2) sl3S_mem)) sl3Q_mem
  have r : sl3U^2*sl3V*(sl3U^2)⁻¹ = a*(sl3V*sl3P) := by
    calc
      _ = sl3U*sl3P*sl3U⁻¹ := by simp [sl3P,sq,mul_assoc]
      _ = _ := by rw [sl3RelUP,mul_inv_cancel_right]; simp [a,mul_assoc]
  have u := sl3G.pow_mem sl3U_mem 2
  exact ⟨_,sl3G.inv_mem u,step _ u _ mh _ (sl3D'.mul_mem hd (sl3D'.inv_mem ma))
    (by rw [r,mul_assoc,inv_mul_cancel_left,e])⟩

-- C′ と G の間で直線系を持たない群を、G 内の共役で E を含む群へ移す。
theorem sl3RotateV {H : Subgroup SL3C} (lo : sl3C' ≤ H) (hi : H ≤ sl3G)
    (nl : ¬ sl3LineSystem H) :
    ∃ y ∈ sl3G, sl3E ≤ sl3Conjugate H y := by
  exact sl3RotateV_of_not_le lo (mt (sl3FixedTriangle hi) nl)

-- E と F の間にある部分群は E か F に限る。
theorem sl3BetweenEF {K : Subgroup SL3C} (lo : sl3E ≤ K) (hi : K ≤ sl3F) :
    K = sl3E ∨ K = sl3F := by
  by_cases le : K ≤ sl3E
  · exact .inl (le_antisymm le lo)
  obtain ⟨g,hg,ng⟩ := Set.not_subset.mp le
  obtain ⟨i,hi',e,he,rfl⟩ := sl3EF.2.2 _ (hi hg)
  have p : sl3P ∈ K := by
    interval_cases i
    · rw [pow_zero,mul_one] at ng; contradiction
    · rw [pow_one] at hg; exact (K.mul_mem_cancel_left (lo he)).mp hg
  right
  apply le_antisymm hi
  apply (Subgroup.closure_le _).mpr
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨lo (sl3CE sl3S_mem),lo (sl3CE sl3T_mem),lo sl3V_mem,p⟩

-- E と G の間にある部分群は E、F、G に限る。
theorem sl3BetweenEG {K : Subgroup SL3C} (lo : sl3E ≤ K) (hi : K ≤ sl3G) :
    K = sl3E ∨ K = sl3F ∨ K = sl3G := by
  by_cases le : K ≤ sl3F
  · exact (sl3BetweenEF lo le).imp_right Or.inl
  obtain ⟨g,hg,ng⟩ := Set.not_subset.mp le
  have gen (B : Subgroup SL3C) (a : sl3F ≤ B) (b : g ∈ B) : sl3G ≤ B := by
    intro x hx
    obtain ⟨i,e⟩ := sl3OutsideF (hi hg) ng x hx
    exact (B.mul_mem_cancel_right (B.inv_mem (B.pow_mem b i))).mp (a e)
  rcases sl3BetweenEF (K := K ⊓ sl3F) (le_inf lo sl3HessianChain.2.2.1) inf_le_right with e|e
  · have norm : K ≤ normalizer (sl3E : Set SL3C) := by
      rw [← e]
      apply le_normalizer_iff.mpr
      intro x hx y hy
      exact ⟨K.mul_mem (K.mul_mem hx hy.1) (K.inv_mem hx),
        (mem_normalizer_iff.mp (sl3F_normal_G (hi hx)) _).mp hy.2⟩
    have u := gen _ sl3E_normal_F (norm hg) sl3U_mem
    exact (sl3P_not_E ((mem_normalizer_iff.mp u _).mp sl3V_mem)).elim
  exact .inr (.inr (le_antisymm hi (gen _ (e.ge.trans inf_le_left) hg)))

-- C′ と G の間で直線系を持たない部分群は E、F、G のいずれかに共役である。
theorem sl3HessianInterval {H : Subgroup SL3C} (lo : sl3C' ≤ H) (hi : H ≤ sl3G)
    (nl : ¬ sl3LineSystem H) : sl3UpToBasis H (fun K => K = sl3E ∨ K = sl3F ∨ K = sl3G) := by
  obtain ⟨y,hy,le⟩ := sl3RotateV lo hi nl
  refine ⟨y,sl3BetweenEG le ?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact sl3G.mul_mem (sl3G.mul_mem hy (hi hg)) (sl3G.inv_mem hy)

end
