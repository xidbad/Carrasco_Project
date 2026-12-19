import SL3.Section3_4.Order168

/-! §3.4.2　8点表示を p.49 の (I) の生成元に対応させる。 -/
open Subgroup Equiv
noncomputable section
local instance sl3Model8Seven : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem sl3X8ne : sl3Y8 * sl3X8 ≠ sl3X8 * sl3Y8 := by decide
theorem sl3Z8out : sl3Z8 ∉ sl3Pair sl3X8 sl3Y8 :=
  sl3OutsidePair (p:=7) (q:=3) (a:=2) (by decide) (by decide) (by decide) sl3X8ne (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem sl3Graph8Card :
    Nat.card (sl3Triple (sl3X8,sl3Ix) (sl3Y8,sl3Iy) (sl3Z8,sl3Iz)) = 168 := by
  refine sl3ISize (x:=(sl3X8,sl3Ix)) (y:=(sl3Y8,sl3Iy)) (z:=(sl3Z8,sl3Iz)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun e => sl3X8ne (congrArg Prod.fst e)) (sl3OutsideProd _ _ _ sl3Z8out)
  · exact Prod.ext (show sl3X8^7 = 1 by decide)
      (show sl3Ix^7 = 1 by decide)
  · exact Prod.ext (show sl3Y8^3 = 1 by decide)
      (show sl3Iy^3 = 1 by decide)
  · exact Prod.ext (show sl3Z8^2 = 1 by decide)
      (show sl3Iz^2 = 1 by decide)
  · exact Prod.ext (show sl3Y8*sl3X8 = sl3X8^2*sl3Y8 by decide)
      (show sl3Iy*sl3Ix = sl3Ix^2*sl3Iy by decide)
  · exact Prod.ext (show sl3X8*sl3Y8 = sl3Y8*sl3X8^4 by decide)
      (show sl3Ix*sl3Iy = sl3Iy*sl3Ix^4 by decide)
  · exact Prod.ext (show sl3Z8*sl3Y8 = sl3Y8^2*sl3Z8 by decide)
      (show sl3Iz*sl3Iy = sl3Iy^2*sl3Iz by decide)
  · exact Prod.ext (show sl3Z8*sl3X8^1*sl3Z8 = sl3X8^3*sl3Y8^2*(sl3Z8*sl3X8^3) by decide)
      (show sl3Iz*sl3Ix^1*sl3Iz = sl3Ix^3*sl3Iy^2*(sl3Iz*sl3Ix^3) by decide)
  · exact Prod.ext (show sl3Z8*sl3X8^2*sl3Z8 = sl3X8^5*(sl3Z8*sl3X8^5) by decide)
      (show sl3Iz*sl3Ix^2*sl3Iz = sl3Ix^5*(sl3Iz*sl3Ix^5) by decide)
  · exact Prod.ext (show sl3Z8*sl3X8^3*sl3Z8 = sl3X8^1*sl3Y8^1*(sl3Z8*sl3X8^1) by decide)
      (show sl3Iz*sl3Ix^3*sl3Iz = sl3Ix^1*sl3Iy^1*(sl3Iz*sl3Ix^1) by decide)
  · exact Prod.ext (show sl3Z8*sl3X8^4*sl3Z8 = sl3X8^6*sl3Y8^1*(sl3Z8*sl3X8^6) by decide)
      (show sl3Iz*sl3Ix^4*sl3Iz = sl3Ix^6*sl3Iy^1*(sl3Iz*sl3Ix^6) by decide)
  · exact Prod.ext (show sl3Z8*sl3X8^5*sl3Z8 = sl3X8^2*(sl3Z8*sl3X8^2) by decide)
      (show sl3Iz*sl3Ix^5*sl3Iz = sl3Ix^2*(sl3Iz*sl3Ix^2) by decide)
  · exact Prod.ext (show sl3Z8*sl3X8^6*sl3Z8 = sl3X8^4*sl3Y8^2*(sl3Z8*sl3X8^4) by decide)
      (show sl3Iz*sl3Ix^6*sl3Iz = sl3Ix^4*sl3Iy^2*(sl3Iz*sl3Ix^4) by decide)

def sl3Model8I : sl3Model8 ≃* sl3I :=
  (sl3TripleEquiv sl3X8 sl3Y8 sl3Z8 sl3Ix sl3Iy sl3Iz (by decide : 0 < 168)
    sl3Model8Card sl3IPerm_card sl3Graph8Card).trans sl3IPermEquiv.symm

theorem sl3Order168I {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]
    (c : Nat.card Γ = 168) : Nonempty (Γ ≃* sl3I) := by
  obtain ⟨e⟩ := sl3Order168Model c
  exact ⟨e.trans sl3Model8I⟩

def sl3X : sl3Model8 := ⟨sl3X8,subset_closure (by simp)⟩
def sl3Y : sl3Model8 := ⟨sl3Y8,subset_closure (by simp)⟩
def sl3Inv8 : sl3Model8 := ⟨sl3Z8,subset_closure (by simp)⟩

-- i ↦ −i による共役で、位数7の元を逆元に移す。
def sl3Reflect : SL3P8 := ⟨![0,6,5,4,3,2,1,7], ![0,6,5,4,3,2,1,7], by decide, by decide⟩

theorem sl3ReflectNormal : sl3Reflect ∈ normalizer (sl3Model8 : Set SL3P8) := by
  have : Finite (Subgroup.closure ({sl3X8,sl3Y8,sl3Z8} : Set SL3P8)) :=
    sl3FiniteCard sl3Model8Card (by decide)
  apply sl3NormalizesClosure
  simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
  rw [show sl3Reflect*sl3X8*sl3Reflect⁻¹ = sl3X8⁻¹ by decide,
    show sl3Reflect*sl3Y8*sl3Reflect⁻¹ = sl3Y8 by decide,
    show sl3Reflect*sl3Z8*sl3Reflect⁻¹ = sl3Z8 by decide]
  exact ⟨sl3Model8.inv_mem sl3X.property,sl3Y.property,sl3Inv8.property⟩

def sl3ModelTwist := sl3Model8.normalizerMonoidHom ⟨sl3Reflect,sl3ReflectNormal⟩

theorem sl3ModelTwistX : sl3ModelTwist sl3X = sl3X⁻¹ := by
  apply Subtype.ext
  exact (by decide : sl3Reflect*sl3X8*sl3Reflect⁻¹ = sl3X8⁻¹)

-- 正規形は xⁱyʲ または xⁱyʲzxᵏ。
set_option maxHeartbeats 1000000 in
theorem sl3ModelWords (g : sl3Model8) :
    (∃ i < 7, ∃ j < 3, g = sl3X^i * sl3Y^j) ∨
    (∃ a : sl3Model8, ∃ i < 7, ∃ j < 3, g = a * (sl3X^i * sl3Y^j * sl3Inv8) * a⁻¹) := by
  let K := sl3Pair sl3X8 sl3Y8
  have kstep : sl3Step (zpowers sl3X8) K sl3Y8 3 :=
    sl3PairStep (p:=7) (by decide) (by decide) (by decide) (a:=2) (by decide) sl3X8ne
  have : Finite K := sl3FiniteCard (show Nat.card K = 21 by
    rw [kstep.1,Nat.card_zpowers,sl3X8ord]) (by decide)
  have x : sl3X8 ∈ K := subset_closure (by simp)
  have y : sl3Y8 ∈ K := subset_closure (by simp)
  have word (u : SL3P8) (hu : u ∈ K) : ∃ i < 7, ∃ j < 3, u = sl3X8^i * sl3Y8^j := by
    obtain ⟨j,hj,a,ha,e⟩ := kstep.2.2 u hu
    obtain ⟨i,hi,rfl⟩ := sl3PowerRange (p:=7) (by decide) (by decide) ha
    exact ⟨i,hi,j,hj,e⟩
  have cos : ∀ u ∈ sl3Model8, u ∈ K ∨ ∃ k ∈ K, ∃ i < 7, u = k*(sl3Z8*sl3X8^i) := by
    refine (sl3Cosets (K:=K) (G:=sl3Model8) (p:=7) (X:={sl3X8,sl3Y8})
      (by decide) ?_ subset_closure ?_ x sl3Z8out (by decide) ?_ ?_).2
    · unfold sl3Model8 sl3Triple; congr 1; ext g; simp; tauto
    · apply Subgroup.closure_mono; intro u hu; simp at hu ⊢; tauto
    · simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
      exact ⟨sl3MoveCycle (by decide),sl3MoveFlip (by decide) y (a:=4) (b:=2) (by decide) (by decide)⟩
    · intro i hi pos
      interval_cases i
      · exact ⟨_,K.mul_mem (K.pow_mem x 3) (K.pow_mem y 2),3,by decide,by decide⟩
      · exact ⟨_,K.pow_mem x 5,5,by decide,by decide⟩
      · exact ⟨_,K.mul_mem (K.pow_mem x 1) (K.pow_mem y 1),1,by decide,by decide⟩
      · exact ⟨_,K.mul_mem (K.pow_mem x 6) (K.pow_mem y 1),6,by decide,by decide⟩
      · exact ⟨_,K.pow_mem x 2,2,by decide,by decide⟩
      · exact ⟨_,K.mul_mem (K.pow_mem x 4) (K.pow_mem y 2),4,by decide,by decide⟩
  rcases cos _ g.property with h|⟨k,hk,l,_,eq⟩
  · obtain ⟨i,hi,j,hj,e⟩ := word _ h
    exact .inl ⟨i,hi,j,hj,Subtype.ext (by rw [coe_mul,coe_pow,coe_pow]; exact e)⟩
  · obtain ⟨i,hi,j,hj,e⟩ := word _ (K.mul_mem (K.pow_mem x l) hk)
    refine .inr ⟨(sl3X^l)⁻¹,i,hi,j,hj,Subtype.ext ?_⟩
    simp only [coe_mul,coe_inv,coe_pow,sl3X,sl3Y,sl3Inv8]
    rw [eq,← e,inv_inv]
    simp [mul_assoc]

end
