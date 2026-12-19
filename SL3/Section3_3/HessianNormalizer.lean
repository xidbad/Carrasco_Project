import SL3.Common.Diagonal
import SL3.Section3_3.HessianLines

/-! §3.3. C′ の生成元の像を順に数え、正規化群が (G) であることを示す。 -/
open Subgroup Matrix
noncomputable section

-- 各ファイバーの大きさを抑えて H の有限性と位数の上界を示す。
theorem sl3FiberBound {H K : Subgroup SL3C} [Finite K] {X : Type} [Finite X]
    (f : H → X) (bound : ∀ a b : H, f a = f b → a.val⁻¹*b.val ∈ K) :
    Finite H ∧ Nat.card H ≤ Nat.card X * Nat.card K := by
  let c := Function.invFun f
  let r (a : H) : K := ⟨(c (f a)).val⁻¹*a.val,
    bound _ a (Function.invFun_eq ⟨a,rfl⟩)⟩
  let t (a : H) := (f a,r a)
  have inj : Function.Injective t := by
    intro a b e
    have h : f a = f b := congrArg Prod.fst e
    have u : (c (f a)).val⁻¹*a.val = (c (f b)).val⁻¹*b.val :=
      congrArg (fun w : X × K => w.2.val) e
    rw [h] at u
    exact Subtype.ext (mul_left_cancel u)
  exact ⟨Finite.of_injective t inj,by rw [← Nat.card_prod]; exact Nat.card_le_card_of_injective t inj⟩

-- C′ の元で S と可換なものは A′ に属する。
theorem sl3Ccomm {u : SL3C} (m : u ∈ sl3C') (e : u*sl3S = sl3S*u) : u ∈ sl3A' := by
  obtain ⟨i,hi,k,hk,rfl⟩ := sl3AC.2.2 _ m
  rw [mul_assoc,← mul_assoc sl3S,← sl3A_comm hk,mul_assoc] at e
  have c : Commute (sl3T^i) sl3S := mul_left_cancel e
  interval_cases i
  · rwa [pow_zero,mul_one]
  · rw [pow_one] at c; exact (sl3NotComm c.eq).elim
  · have t := c.pow_left 2
    rw [← pow_mul,show 2*2 = 3+1 by decide,pow_succ,sl3RelT3,one_mul] at t
    exact (sl3NotComm t.eq).elim

-- S と T の両方と可換な行列は中心に属する。
theorem sl3STScalar {g : SL3C} (s : g*sl3S = sl3S*g) (t : g*sl3T = sl3T*g) :
    g ∈ sl3Center := by
  let f : Fin 3 → ℕ := ![0,1,2]
  have diag : sl3S.val = diagonal (fun i => sl3Omega ^ f i) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl3S,diagonal,f]
  have inj : Function.Injective (fun i => sl3Omega ^ f i) := by
    have h : IsPrimitiveRoot sl3Omega 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    have b : ∀ i, f i < 3 := by decide
    have fi : Function.Injective f := by unfold Function.Injective; decide
    exact fun i j e => fi (h.pow_inj (b i) (b j) e)
  obtain ⟨a,ha⟩ := sl3DiagonalCentralizer diag inj s
  have val (i j : Fin 3) (e : sl3T.val i j = 1) : a i = a j := by
    have u := congrArg (fun k : SL3C => k.val i j) t
    simp only [SpecialLinearGroup.coe_mul,ha,diagonal_mul,mul_diagonal,e,mul_one,one_mul] at u
    exact u
  apply sl3ScalarDiag ha
  intro i
  fin_cases i
  · rfl
  · exact (val 0 1 rfl).symm
  · exact val 2 0 rfl

-- a と b による x の共役像が等しければ a⁻¹b は x と可換である。
theorem sl3SameImage {a b x : SL3C} (e : MulAut.conj a x = MulAut.conj b x) :
    a⁻¹*b*x = x*(a⁻¹*b) := by
  apply mul_left_cancel (a := a)
  rw [← mul_assoc,mul_inv_cancel_left,← mul_assoc _ x,← mul_assoc,
    ← MulAut.conj_apply,e,MulAut.conj_apply,inv_mul_cancel_right]

-- SL(3, ℂ) における C′ の正規化群を表す。
abbrev sl3CN := normalizer (sl3C' : Set SL3C)
-- C′ の正規化群のうち S と可換な元からなる部分群を表す。
abbrev sl3CS := sl3CN ⊓ centralizer ({sl3S} : Set SL3C)

-- C′ を正規化し S と可換な元は高々27個である。
theorem sl3CSbound : Finite sl3CS ∧ Nat.card sl3CS ≤ 27 := by
  have := sl3FiniteCard sl3Center_card (by decide)
  have := sl3FiniteCard sl3A_card (by decide)
  have s (g : sl3CS) : sl3S*g.val = g.val*sl3S :=
    mem_centralizer_iff.mp g.property.2 _ (by simp)
  have img (g : sl3CS) : MulAut.conj g.val sl3T * sl3T⁻¹ ∈ sl3A' := by
    have t : sl3T ∈ sl3C' := subset_closure (by simp)
    apply sl3Ccomm (sl3C'.mul_mem ((mem_normalizer_iff.mp g.property.1 _).mp t) (sl3C'.inv_mem t))
    let f := MulAut.conj g.val
    have fs : f sl3S = sl3S := by
      simp [f,← s g]
    have fz : f sl3Z = sl3Z := by simp [f,mem_center_iff.mp sl3Z_center]
    have a := congrArg f sl3RelTS
    rw [map_mul,map_mul,map_mul,fs,fz] at a
    have b : sl3T⁻¹*(sl3Z*sl3S) = sl3S*sl3T⁻¹ := by
      apply mul_right_cancel (b := sl3T)
      rw [mul_assoc,← sl3RelTS,inv_mul_cancel_left,inv_mul_cancel_right]
    have u : f sl3T*sl3T⁻¹*(sl3Z*sl3S) = (sl3Z*sl3S)*(f sl3T*sl3T⁻¹) := by
      rw [mul_assoc,b,← mul_assoc,a,mul_assoc]
    rw [← mul_assoc,mem_center_iff.mp sl3Z_center, mul_assoc sl3Z,mul_assoc sl3Z sl3S] at u
    exact mul_left_cancel (a := sl3Z) u
  let f (g : sl3CS) : sl3A' := ⟨_,img g⟩
  have h := sl3FiberBound (K := sl3Center) f (by
    intro a b e
    have hx : MulAut.conj a.val sl3T = MulAut.conj b.val sl3T :=
      mul_right_cancel (b := sl3T⁻¹) (congrArg Subtype.val e)
    exact sl3STScalar (((show Commute a.val sl3S from (s a).symm).inv_left.mul_left
      (show Commute b.val sl3S from (s b).symm)).eq) (sl3SameImage hx))
  rw [sl3A_card,sl3Center_card] at h
  exact h

-- C′ の正規化群はヘッセ群 G に一致する。
theorem sl3HessianNormalizer : sl3CN = sl3G := by
  classical
  have := sl3FiniteCard sl3C_card (by decide)
  have := sl3CSbound.1
  have z : sl3Center ≤ sl3C' := by rw [sl3CenterGen]; exact zpowers_le.mpr sl3Z_mem_C
  let p (v : sl3C') := v.val ∈ sl3Center
  have cp : Nat.card {v : sl3C' // ¬ p v} = 24 := by
    have h := Nat.card_congr (Equiv.sumCompl p)
    have d : Nat.card {v : sl3C' // p v} = 3 :=
      (Nat.card_congr (subgroupOfEquivOfLe z).toEquiv).trans sl3Center_card
    rw [Nat.card_sum,d,sl3C_card] at h
    omega
  have img (g : sl3CN) : MulAut.conj g.val sl3S ∈ sl3C' :=
    (mem_normalizer_iff.mp g.property _).mp (subset_closure (by simp))
  have ns (g : sl3CN) : MulAut.conj g.val sl3S ∉ sl3Center := by
    intro e
    have h := mem_center_iff.mp e (MulAut.conj g.val sl3T)
    rw [← map_mul,← map_mul] at h
    exact sl3NotComm ((MulAut.conj g.val).injective h)
  let f (g : sl3CN) : {v : sl3C' // ¬ p v} := ⟨⟨_,img g⟩,ns g⟩
  obtain ⟨fin,card⟩ := sl3FiberBound (K := sl3CS) f (by
    intro a b e
    refine ⟨sl3CN.mul_mem (sl3CN.inv_mem a.property) b.property,mem_centralizer_iff.mpr ?_⟩
    rintro _ rfl
    exact (sl3SameImage (a := a.val) (b := b.val) (x := sl3S)
      (congrArg (fun v => v.val.val) e)).symm)
  rw [cp] at card
  have lo : sl3G ≤ sl3CN := le_normalizer.trans (sl3NormalizeC
    (sl3HessianChain.2.2.1.trans sl3HessianChain.2.2.2) le_rfl)
  symm
  apply Subgroup.eq_of_le_of_card_ge lo
  rw [sl3G_card]
  have b := sl3CSbound.2
  omega

end
