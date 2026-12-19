import SL3.Section32.Imprimitive

/-! §§3.1–3.2. 基底変換を行列式 1 に正規化し、定義26から定理27の置換像を作る。 -/
open Matrix Module
noncomputable section

abbrev SL3Basis := Basis (Fin 3) ℂ Vec3C

theorem sl3Coordinates (b : SL3Basis) :
    ∃ P : SL3C, ∀ (g : SL3C) i j,
      (P * g * P⁻¹).val i j = b.equivFun (g.val *ᵥ b j) i := by
  let M := LinearMap.toMatrix' b.equivFun.toLinearMap
  have hd : M.det ≠ 0 :=
    (b.equivFun.isUnit_det (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)).ne_zero
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq M.det⁻¹ (by decide : 0 < 3)
  have hn : r ≠ 0 := by intro e; simp [e] at hr; exact hd hr.symm
  let P : SL3C := ⟨r • M, by rw [det_smul,Fintype.card_fin,hr,inv_mul_cancel₀ hd]⟩
  have act (x : Vec3C) : P.val *ᵥ x = r • b.equivFun x := by
    simp [P,M,smul_mulVec]
  refine ⟨P,fun g i j => ?_⟩
  have ej : b.equivFun (b j) = Pi.single j 1 := by
    ext k
    simp [Basis.equivFun_self,Pi.single_apply,eq_comm]
  have e : (P * g * P⁻¹).val *ᵥ (P.val *ᵥ b j) = P.val *ᵥ (g.val *ᵥ b j) := by
    rw [mulVec_mulVec, mulVec_mulVec]
    change ((P*g*P⁻¹)*P).val *ᵥ b j = (P*g).val *ᵥ b j
    simp
  rw [act,act,ej,mulVec_smul,mulVec_single] at e
  simpa [hn] using congrFun e i

def sl3Permutes (b : SL3Basis) (g : SL3C) (σ : Perm3C) :=
  ∀ i, ∃ c : ℂ, c ≠ 0 ∧ g.val *ᵥ b i = c • b (σ i)

theorem sl3Permutes_unique {b : SL3Basis} {g : SL3C} {σ τ : Perm3C}
    (h : sl3Permutes b g σ) (k : sl3Permutes b g τ) : σ = τ := by
  apply Equiv.ext; intro i
  obtain ⟨c,hc,e⟩ := h i
  obtain ⟨d,_,f⟩ := k i
  by_contra ne
  have a := congrFun (congrArg b.equivFun (e.symm.trans f)) (σ i)
  simp only [map_smul,Pi.smul_apply,Basis.equivFun_self,ite_eq_right (Ne.symm ne),ite_true,smul_eq_mul,mul_one,mul_zero] at a
  exact hc a

theorem sl3LineAction (G : Subgroup SL3C) (h : sl3LineSystem G) :
    ∃ (b : SL3Basis) (ρ : G →* Perm3C), ∀ g : G, sl3Permutes b g.val (ρ g) := by
  obtain ⟨b,hb⟩ := h
  choose f hf using fun g : G => hb g.val g.property
  refine ⟨b,⟨⟨f,?_⟩,?_⟩,hf⟩
  · apply sl3Permutes_unique (hf 1)
    intro i
    exact ⟨1,one_ne_zero,by simp⟩
  · intro g k
    apply sl3Permutes_unique (hf (g*k))
    intro i
    obtain ⟨c,hc,ec⟩ := hf k i
    obtain ⟨d,hd,ed⟩ := hf g (f k i)
    refine ⟨c*d,mul_ne_zero hc hd,?_⟩
    change (g.val.val * k.val.val) *ᵥ b i = _ • b (f g (f k i))
    rw [← mulVec_mulVec,ec,mulVec_smul,ed,mul_smul]

theorem sl3NoFixedLine {G : Subgroup SL3C} (h : ¬ sl3Reducible G)
    (b : SL3Basis) (ρ : G →* Perm3C) (hp : ∀ g : G, sl3Permutes b g.val (ρ g))
    (i : Fin 3) : ∃ g : G, ρ g i ≠ i := by
  by_contra! fixed
  apply h
  refine ⟨Submodule.span ℂ {b i}, mt Submodule.span_singleton_eq_bot.mp (b.ne_zero i),?_,?_⟩
  · intro e
    obtain ⟨j,hj⟩ := exists_ne i
    have m : b j ∈ Submodule.span ℂ {b i} := by rw [e]; exact Submodule.mem_top
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp m
    have bad := congrFun (congrArg b.equivFun ha) j
    simp [Basis.equivFun_self,hj.symm] at bad
  · intro g hg v hv
    obtain ⟨c,_,hc⟩ := hp ⟨g,hg⟩ i
    rw [fixed] at hc
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact Submodule.mem_span_singleton.mpr ⟨d*c,by rw [mulVec_smul,hc,mul_smul]⟩

/-- 3文字で共通の固定点がなければ、置換像は3巡回を含む。 -/
theorem sl3HasCycle {G : Subgroup SL3C} (ρ : G →* Perm3C)
    (h : ∀ i, ∃ g : G, ρ g i ≠ i) : ∃ g : G, ρ g = sl3Tau := by
  by_contra! no
  have no2 (g : G) : ρ g ≠ sl3Tau * sl3Tau := by
    intro e
    apply no (g*g)
    rw [map_mul,e]
    decide
  have fixed (g : G) (i : Fin 3) (hne : ρ g ≠ 1) (he : ρ g i = i) : False := by
    obtain ⟨k,hk⟩ := h i
    have a := no (g*k)
    have b := no2 (g*k)
    rw [map_mul] at a b
    have c := no k
    have d := no2 k
    rcases sl3SixPermutations (ρ g) with e|e|e|e|e|e
    · exact hne e
    · exact no g e
    · exact no2 g e
    all_goals
      rw [e] at a b he
      rcases sl3SixPermutations (ρ k) with f|f|f|f|f|f
      · exact hk (by rw [f]; rfl)
      · exact c f
      · exact d f
      all_goals rw [f] at a b hk; first | exact hk he | exact a (by decide) | exact b (by decide)
  obtain ⟨g,hg⟩ := h 0
  have ne : ρ g ≠ 1 := by intro e; exact hg (by rw [e]; rfl)
  rcases sl3SixPermutations (ρ g) with e|e|e|e|e|e
  · exact ne e
  · exact no g e
  · exact no2 g e
  · exact fixed g 0 ne (by rw [e]; decide)
  · exact fixed g 1 ne (by rw [e]; decide)
  · exact fixed g 2 ne (by rw [e]; decide)

theorem sl3DiagonalSupport (D g : SL3C) {x y z : ℂ}
    (hd : D.val = !![x,0,0;0,y,0;0,0,z]) (i j : Fin 3) (h : g.val i j = 0) :
    (D*g*D⁻¹).val i j = 0 := by
  let v : Vec3C := ![x,y,z]
  have e : D.val = diagonal v := by
    rw [hd]; ext k l; fin_cases k <;> fin_cases l <;> simp [diagonal,v]
  have ne : v j ≠ 0 := by
    have det := D.property
    rw [hd] at det
    simp [det_fin_three] at det
    fin_cases j <;> simp [v] <;> intro bad <;> simp [bad] at det
  have eq : (D*g*D⁻¹).val * D.val = D.val * g.val := by
    change ((D*g*D⁻¹)*D).val = (D*g).val
    simp
  rw [e] at eq
  have u := congrFun (congrFun eq i) j
  rw [mul_diagonal,diagonal_mul,h,mul_zero] at u
  exact (mul_eq_zero.mp u).resolve_right ne

/-- §3.7 第2項。定義26から出発し、§3.2 の T, Q を得る。 -/
theorem sl3ImprimitiveClassification (G : Subgroup SL3C) (h : sl3Imprimitive G) :
    sl3UpToBasis G (fun K => sl3TypeC K ∨ sl3TypeD K) := by
  obtain ⟨b,ρ,hp⟩ := sl3LineAction G h.2
  obtain ⟨t,ht⟩ := sl3HasCycle ρ (sl3NoFixedLine h.1 b ρ hp)
  obtain ⟨P,he⟩ := sl3Coordinates b
  have supp (g : G) (i j : Fin 3) (ne : i ≠ ρ g j) : (P*g.val*P⁻¹).val i j = 0 := by
    obtain ⟨c,_,hc⟩ := hp g j
    rw [he,hc,map_smul,Pi.smul_apply,Basis.equivFun_self,ite_eq_right (Ne.symm ne),smul_zero]
  let M := P*t.val*P⁻¹
  have st := supp t
  rw [ht] at st
  have mat : M.val = !![0,M.val 0 1,0;0,0,M.val 1 2;M.val 2 0,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact st _ _ (by decide)
  obtain ⟨D,hd,x,y,z,diag⟩ := sl3NormalizeCycle M _ _ _ mat
  let R := D*P
  have eq (g : SL3C) : R*g*R⁻¹ = D*(P*g*P⁻¹)*D⁻¹ := by simp [R,mul_assoc]
  let f : G ≃* sl3Conjugate G R :=
    G.equivMapOfInjective (MulAut.conj R).toMonoidHom (MulAut.conj R).injective
  have ft : (f t).val = sl3T := (eq t.val).trans hd
  have tm : sl3T ∈ sl3Conjugate G R := ft ▸ (f t).property
  refine ⟨R,sl3Section32 _ (ρ.comp f.symm.toMonoidHom) ?_ tm ?_⟩
  · intro g i j ne
    obtain ⟨k,rfl⟩ := f.surjective g
    change i ≠ ρ (f.symm (f k)) j at ne
    rw [f.symm_apply_apply] at ne
    change (R*k.val*R⁻¹).val i j = 0
    rw [eq]
    exact sl3DiagonalSupport D _ diag i j (supp k i j ne)
  · change ρ (f.symm ⟨sl3T,tm⟩) = _
    rw [show (⟨sl3T,tm⟩ : sl3Conjugate G R) = f t from Subtype.ext ft.symm,
      f.symm_apply_apply,ht]

end
