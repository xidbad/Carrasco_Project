import SL3.Section3_2.Coordinates
import SL3.Section3_3.HessianOrders

/-! §3.3　C′ の正規化と、共役による直線系の移し替え。 -/
open Subgroup Matrix Module
noncomputable section

-- E と G の間にある部分群の正規化群は C′ を正規化する。
theorem sl3NormalizeC {K : Subgroup SL3C} (lo : sl3E ≤ K) (hi : K ≤ sl3G) :
    normalizer (K : Set SL3C) ≤ normalizer (sl3C' : Set SL3C) := by
  intro g hg
  let f := MulAut.conj g
  have two (a : SL3C) (h : a ∈ sl3E) (e : a^2 = 1) : f a ∈ sl3F := by
    have m : f a ∈ sl3G := hi ((mem_normalizer_iff.mp hg a).mp (lo h))
    have u := sl3FG.2.1 _ m
    rwa [pow_succ _ 2,← map_pow,e,map_one,one_mul] at u
  have q : sl3MinusSwap ∈ sl3E :=
    sl3V_sq ▸ sl3E.pow_mem (show sl3V ∈ sl3E from subset_closure (by simp)) 2
  have step (a : SL3C) (h : a ∈ sl3E) (e : a^3 = 1)
      (flip : sl3MinusSwap * a = a^2 * sl3MinusSwap) : f a ∈ sl3C' := by
    have hh : (a * sl3MinusSwap)^2 = 1 := by
      rw [sq,mul_assoc,← mul_assoc sl3MinusSwap,flip,mul_assoc _ sl3MinusSwap,← sq,
        sl3RelQ2,mul_one,← pow_succ',e]
    have m := two _ (sl3E.mul_mem h q) hh
    rw [map_mul] at m
    have t := (sl3F.mul_mem_cancel_right (two _ q sl3RelQ2)).mp m
    have u := sl3C'.pow_mem (sl3CD.2.1 _ (sl3DE.2.1 _ (sl3EF.2.1 _ t))) 2
    rwa [← pow_mul,← pow_mul,← pow_mul,show 2*2*2*2 = 3*5+1 by decide,pow_succ,pow_mul,
      ← map_pow,e,map_one,one_pow,one_mul] at u
  have : Finite (Subgroup.closure ({sl3S,sl3T} : Set SL3C)) := sl3FiniteCard sl3C_card (by decide)
  apply sl3NormalizesClosure
  simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
  exact ⟨step _ (subset_closure (by simp)) sl3RelS3 sl3RelQS,
    step _ (subset_closure (by simp)) sl3RelT3 sl3RelQT⟩

-- 基底が張る3直線を行列が置換することを表す。
def sl3OnLines (b : SL3Basis) (g : SL3C) := ∃ σ : Perm3C, sl3Permutes b g σ

-- 同じ直線系を置換する二つの行列の積もその直線系を置換する。
theorem sl3OnLines_mul {b : SL3Basis} {g h : SL3C}
    (a : sl3OnLines b g) (d : sl3OnLines b h) : sl3OnLines b (g*h) := by
  obtain ⟨σ,s⟩ := a
  obtain ⟨τ,t⟩ := d
  refine ⟨σ*τ,fun i => ?_⟩
  obtain ⟨c,hc,ec⟩ := t i
  obtain ⟨k,hk,ek⟩ := s (τ i)
  exact ⟨c*k,mul_ne_zero hc hk,by
    rw [SpecialLinearGroup.coe_mul,← mulVec_mulVec,ec,mulVec_smul,ek,mul_smul]; rfl⟩

-- 直線系を置換する行列の冪も同じ直線系を置換する。
theorem sl3OnLines_pow {b : SL3Basis} {g : SL3C}
    (h : sl3OnLines b g) (i : ℕ) : sl3OnLines b (g^i) := by
  induction i with
  | zero => exact ⟨1,fun i => ⟨1,one_ne_zero,by simp⟩⟩
  | succ i ih => rw [pow_succ]; exact sl3OnLines_mul ih h

-- C′ の各元は標準基底の張る直線を置換する。
theorem sl3COnLines : ∀ g ∈ sl3C', sl3OnLines (Pi.basisFun ℂ (Fin 3)) g := by
  let b : SL3Basis := Pi.basisFun ℂ (Fin 3)
  have nz : sl3Omega ≠ 0 := Complex.exp_ne_zero _
  have s : sl3OnLines b sl3S := by
    refine ⟨1,fun i => ⟨sl3Omega^i.val,pow_ne_zero _ nz,?_⟩⟩
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [sl3S,b,Pi.basisFun_apply,Pi.single_apply,mulVec,dotProduct]
  have t : sl3OnLines b sl3T := by
    refine ⟨sl3Tau,fun i => ⟨1,one_ne_zero,?_⟩⟩
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [sl3T,b,Pi.basisFun_apply,Pi.single_apply,mulVec,dotProduct,
        sl3Tau,Equiv.swap_apply_def]
  intro g hg
  obtain ⟨i,_,k,hk,rfl⟩ := sl3AC.2.2 _ hg
  obtain ⟨j,_,a,ha,rfl⟩ := sl3ZA.2.2 _ hk
  have m : sl3OnLines b a := by
    obtain ⟨l,_,e⟩ := (sl3Example45 a).mp ha
    exact ⟨1,fun i => ⟨sl3Omega^l,pow_ne_zero _ nz,by
      rw [← e]; ext j; simp [scalar,mulVec,diagonal_dotProduct]⟩⟩
  exact sl3OnLines_mul (sl3OnLines_mul m (sl3OnLines_pow s _)) (sl3OnLines_pow t _)

-- C′ が置換する直線系の存在を示す。
theorem sl3CLines : sl3LineSystem sl3C' := ⟨_,sl3COnLines⟩

-- 共役で移した群には対応する直線系が存在する。
theorem sl3Conjugate_lines {K : Subgroup SL3C} (h : sl3LineSystem K) (P : SL3C) :
    sl3LineSystem (sl3Conjugate K P) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b.map (SpecialLinearGroup.toLin' P),?_⟩
  rintro _ ⟨k,hk,rfl⟩
  obtain ⟨σ,hσ⟩ := hb _ hk
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨a,ha,e⟩ := hσ i
  refine ⟨a,ha,?_⟩
  change (P*k*P⁻¹).val *ᵥ (P.val *ᵥ b i) = a • (P.val *ᵥ b (σ i))
  rw [mulVec_mulVec,← SpecialLinearGroup.coe_mul,inv_mul_cancel_right,
    SpecialLinearGroup.coe_mul,← mulVec_mulVec,e,mulVec_smul]

-- P による共役の後に P⁻¹ で共役すると元の部分群に戻る。
theorem sl3Conjugate_cancel (K : Subgroup SL3C) (P : SL3C) :
    sl3Conjugate (sl3Conjugate K P) P⁻¹ = K := by
  unfold sl3Conjugate
  rw [Subgroup.map_map]
  have eq : (MulAut.conj P⁻¹).toMonoidHom.comp (MulAut.conj P).toMonoidHom = MonoidHom.id _ := by
    apply MonoidHom.ext; intro x
    change P⁻¹ * (P*x*P⁻¹) * (P⁻¹)⁻¹ = x
    simp [mul_assoc]
  rw [eq,Subgroup.map_id]

end
