import SL3.Section3_3.HessianLines
import SL3.Section3_4.PairBlocks

/-! 定理38の補足。二項二十面体群に射影するブロック群で、行列式の5乗根の
寄与も数える。得られる部分群には非自明なスカラー行列がない。 -/
open Matrix Subgroup
noncomputable section

def sl3LargeBlock (G : Subgroup SL3C) : Prop :=
  ∃ L : Subgroup SL3C, L ≤ G ∧ sl3Reducible L ∧ 600 ∣ Nat.card L ∧
    ∀ x ∈ L, x ∈ sl3Center → x = 1

theorem sl3DetShift (P x : SL3C) :
    ((P*x*P⁻¹).val - 1).det = (x.val - 1).det := by
  have e : (P*x*P⁻¹).val - 1 = P.val * (x.val - 1) * (P⁻¹).val := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,← SpecialLinearGroup.coe_mul,
      ← SpecialLinearGroup.coe_mul,← SpecialLinearGroup.coe_mul,mul_inv_cancel,
      SpecialLinearGroup.coe_one]
  rw [e,det_mul,det_mul,P.property,(P⁻¹).property,one_mul,mul_one]

theorem sl3FiveNoFixed {x P : SL3C} {a b : ℂ} (o : orderOf x = 5)
    (d : (P*x*P⁻¹).val = diagonal ![a,a,b]) : (x.val - 1).det ≠ 0 := by
  have m := (P*x*P⁻¹).property
  rw [d,det_diagonal] at m
  have e : a*a*b = 1 := by simpa [Fin.prod_univ_succ,mul_assoc] using m
  have p : a^5 = 1 := by
    have u : (P*x*P⁻¹)^5 = 1 := by
      change (MulAut.conj P x)^5 = 1
      rw [← map_pow,orderOf_dvd_iff_pow_eq_one.mp o.dvd,map_one]
    have t := congrArg (fun g : SL3C => g.val 0 0) u
    simp only [SpecialLinearGroup.coe_pow,d,diagonal_pow,diagonal_apply_eq,Pi.pow_apply,
      SpecialLinearGroup.coe_one,one_apply_eq] at t
    exact t
  intro h
  rw [← sl3DetShift P,d,← diagonal_one,diagonal_sub,det_diagonal] at h
  have t : a = 1 ∨ b = 1 := by simpa [Fin.prod_univ_succ,sub_eq_zero] using h
  have ha : a = 1 := by
    rcases t with r|r
    · exact r
    rw [r,mul_one,← sq] at e
    rw [show 5 = 2*2+1 by decide,pow_succ,pow_mul,e,one_pow,one_mul] at p
    exact p
  rw [ha,one_mul,one_mul] at e
  have one : x = 1 := by
    apply (MulAut.conj P).injective
    rw [map_one]
    apply Subtype.ext
    change (P*x*P⁻¹).val = _
    rw [d,ha,e,SpecialLinearGroup.coe_one,← diagonal_one]
    congr 1; funext i; fin_cases i <;> rfl
  rw [one,orderOf_one] at o
  contradiction

theorem sl3DetPartCenter {H : Subgroup SL3BlockGL} {w : SL3BlockGL} (hw : w ∈ sl3DetPart H 5)
    (h : sl3Embed w ∈ sl3Center) : sl3Embed w = 1 := by
  obtain ⟨i,_,e⟩ := (sl3Example45 _).mp h
  have t := congrFun (congrFun e 0) 0
  change scalar (Fin 3) (sl3Omega^i) 0 0 = w.val.det⁻¹ at t
  have u : (sl3Omega^i)^5 = 1 := by
    have r : sl3Omega^i = w.val.det⁻¹ := by simpa using t
    rw [r,inv_pow,show w.val.det^5 = 1 from sl3DetPower (⟨w,hw⟩ : sl3DetPart H 5),inv_one]
  have v : (sl3Omega^i)^3 = 1 := by rw [← pow_mul,mul_comm,pow_mul,sl3Omega_cube,one_pow]
  have q : sl3Omega^i = 1 := by
    have l : (sl3Omega^i)^6 = 1 := by rw [show 6 = 3*2 by decide,pow_mul,v,one_pow]
    rwa [pow_succ,u,one_mul] at l
  exact Subtype.ext (by rw [← e,q,map_one]; rfl)

theorem sl3PullLargeBlock {K : Subgroup SL3C} (r : sl3Reducible K)
    {P : SL3C} {H : Subgroup SL3BlockGL} (t : H.map sl3Embed = sl3Conjugate K P)
    (big : 600 ∣ Nat.card (sl3DetPart H 5)) : sl3LargeBlock K := by
  let B := (sl3DetPart H 5).map sl3Embed
  let L := sl3Conjugate B P⁻¹
  have le : B ≤ sl3Conjugate K P := t ▸ (show B ≤ H.map sl3Embed from map_mono inf_le_left)
  have lk : L ≤ K := by
    have u : L ≤ sl3Conjugate (sl3Conjugate K P) P⁻¹ := map_mono le
    rwa [sl3Conjugate_cancel] at u
  obtain ⟨W,m,n,s⟩ := r
  refine ⟨L,lk,⟨W,m,n,fun g hg => s g (lk hg)⟩,?_,?_⟩
  · unfold L sl3Conjugate B
    rwa [card_map_of_injective (MulAut.conj P⁻¹).injective,card_map_of_injective sl3Embed_injective]
  · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩ h
    let y := sl3Embed w
    change P⁻¹*y*(P⁻¹)⁻¹ ∈ sl3Center at h
    have u := mem_center_iff.mp h P
    have eq : P⁻¹*y*(P⁻¹)⁻¹ = y := by
      calc
        _ = P*(P⁻¹*y*(P⁻¹)⁻¹)*P⁻¹ := by rw [u,mul_inv_cancel_right]
        _ = _ := by group
    rw [eq] at h
    exact eq.trans (sl3DetPartCenter hw h)

end
