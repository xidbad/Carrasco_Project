import SL3.Section3_3.HessianOrders
import SL3.Section3_4.FourthRoots

/-! 定理42の第1項 (p.47) の検証。9乗根の対角部分群とその巡回拡大。 -/
open Matrix Subgroup
noncomputable section

set_option maxHeartbeats 800000 in
def sl3DiagNine : Subgroup SL3C where
  carrier := {g | ∃ a b c : ℂ, g.val = diagonal ![a,b,c] ∧ a^9 = 1 ∧ b^9 = 1 ∧ c^9 = 1}
  one_mem' := by
    refine ⟨1,1,1,?_,one_pow _,one_pow _,one_pow _⟩
    rw [SpecialLinearGroup.coe_one,← diagonal_one]
    congr 1; funext i; fin_cases i <;> rfl
  mul_mem' := by
    rintro g h ⟨a,b,c,e,u,v,w⟩ ⟨x,y,z,f,r,s,t⟩
    refine ⟨a*x,b*y,c*z,?_,by rw [mul_pow,u,r,one_mul],by rw [mul_pow,v,s,one_mul],
      by rw [mul_pow,w,t,one_mul]⟩
    rw [SpecialLinearGroup.coe_mul,e,f,diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> rfl
  inv_mem' := by
    rintro g ⟨a,b,c,e,u,v,w⟩
    have p : g^9 = 1 := by
      apply Subtype.ext
      rw [SpecialLinearGroup.coe_pow,e,diagonal_pow,SpecialLinearGroup.coe_one,← diagonal_one]
      congr 1; funext i; fin_cases i <;> simp [u,v,w]
    refine ⟨a^8,b^8,c^8,?_,by rw [← pow_mul,mul_comm,pow_mul,u,one_pow],
      by rw [← pow_mul,mul_comm,pow_mul,v,one_pow],by rw [← pow_mul,mul_comm,pow_mul,w,one_pow]⟩
    rw [show g⁻¹ = g^8 from inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact p),
      SpecialLinearGroup.coe_pow,e,diagonal_pow]
    congr 1; funext i; fin_cases i <;> rfl

theorem sl3NineDet {g : SL3C} {a b c : ℂ} (e : g.val = diagonal ![a,b,c]) :
    a*b*c = 1 := by
  have t := g.property
  rw [e,det_diagonal] at t
  simpa [Fin.prod_univ_succ,mul_assoc] using t

def sl3NinePair (i : Fin 9 × Fin 9) : sl3DiagNine := by
  let a := sl3Root 9 ^ i.1.val
  let b := sl3Root 9 ^ i.2.val
  have r : sl3Root 9 ^ 9 = 1 := (Complex.isPrimitiveRoot_exp 9 (by decide)).pow_eq_one
  have u : a^9 = 1 := by unfold a; rw [← pow_mul,mul_comm,pow_mul,r,one_pow]
  have v : b^9 = 1 := by unfold b; rw [← pow_mul,mul_comm,pow_mul,r,one_pow]
  have w : (a*b)^9 = 1 := by rw [mul_pow,u,v,one_mul]
  have n : a*b ≠ 0 := by intro h; rw [h,zero_pow (by decide : 9 ≠ 0)] at w; exact zero_ne_one w
  exact ⟨⟨diagonal ![a,b,(a*b)⁻¹],by
    simpa [det_diagonal,Fin.prod_univ_succ,mul_assoc] using mul_inv_cancel₀ n⟩,
    a,b,(a*b)⁻¹,rfl,u,v,by rw [inv_pow,w,inv_one]⟩

theorem sl3DiagNineCard : Nat.card sl3DiagNine = 81 := by
  have r : IsPrimitiveRoot (sl3Root 9) 9 := Complex.isPrimitiveRoot_exp 9 (by decide)
  have bij : Function.Bijective sl3NinePair := by
    constructor
    · intro i j e
      have t : diagonal ![sl3Root 9^i.1.val,sl3Root 9^i.2.val,
          (sl3Root 9^i.1.val*sl3Root 9^i.2.val)⁻¹] =
          diagonal ![sl3Root 9^j.1.val,sl3Root 9^j.2.val,
          (sl3Root 9^j.1.val*sl3Root 9^j.2.val)⁻¹] :=
        congrArg (fun x : sl3DiagNine => x.val.val) e
      exact Prod.ext (Fin.ext (r.pow_inj i.1.isLt j.1.isLt (congrFun (diagonal_injective t) 0)))
        (Fin.ext (r.pow_inj i.2.isLt j.2.isLt (congrFun (diagonal_injective t) 1)))
    · rintro ⟨g,⟨a,b,c,e,u,v,_⟩⟩
      obtain ⟨i,hi,ei⟩ := r.eq_pow_of_pow_eq_one u
      obtain ⟨j,hj,ej⟩ := r.eq_pow_of_pow_eq_one v
      refine ⟨(⟨i,hi⟩,⟨j,hj⟩),Subtype.ext (Subtype.ext ?_)⟩
      change diagonal ![sl3Root 9^i,sl3Root 9^j,(sl3Root 9^i*sl3Root 9^j)⁻¹] = g.val
      rw [ei,ej,inv_eq_of_mul_eq_one_right (sl3NineDet e),e]
  rw [← Nat.card_congr (Equiv.ofBijective sl3NinePair bij),Nat.card_prod,Nat.card_fin]

def sl3Delta243 := sl3DiagNine ⊔ zpowers sl3T

theorem sl3DeltaStep : sl3Step sl3DiagNine sl3Delta243 sl3T 3 := by
  have rot (g : SL3C) (h : g ∈ sl3DiagNine) : MulAut.conj sl3T g ∈ sl3DiagNine := by
    obtain ⟨a,b,c,e,u,v,w⟩ := h
    have m := sl3RotateDiagonal (P:=1) (g:=g) (a:=a) (b:=b) (c:=c) (by simpa using e)
    exact ⟨b,c,a,by simpa using m,v,w,u⟩
  apply sl3Extension rfl
  · apply mem_normalizer_iff.mpr
    intro g
    refine ⟨rot g,fun h => ?_⟩
    have m := rot _ (rot _ h)
    change sl3T*(sl3T*(sl3T*g*sl3T⁻¹)*sl3T⁻¹)*sl3T⁻¹ ∈ sl3DiagNine at m
    rw [show sl3T*(sl3T*(sl3T*g*sl3T⁻¹)*sl3T⁻¹)*sl3T⁻¹ = sl3T^3*g*(sl3T^3)⁻¹ by simp [pow_succ,mul_assoc],
      sl3RelT3,one_mul,inv_one,mul_one] at m
    exact m
  · rw [sl3RelT3]; exact one_mem _
  · rintro ⟨a,b,c,e,_⟩
    have u := congrFun (congrFun e 0) 1
    simp [sl3T,diagonal] at u

set_option maxHeartbeats 600000 in
theorem sl3NineCycle {g : SL3C} (m : g ∈ sl3DiagNine) (j : ℕ) (lo : 0 < j) (hi : j < 3) :
    (g*sl3T^j)^3 = 1 := by
  obtain ⟨a,b,c,e,_⟩ := m
  have d := sl3NineDet e
  apply Subtype.ext
  interval_cases j <;>
    simp only [pow_succ,pow_zero,one_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one,e] <;>
    ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [sl3T,Matrix.mul_apply,Fin.sum_univ_succ,diagonal] <;>
    linear_combination d

theorem sl3Theorem42Counterexample :
    sl3Center ≤ sl3Delta243 ∧ Nat.card sl3Delta243 = 3^4*3 ∧
    (∀ g ∈ sl3Delta243, g^9 = 1) ∧ ¬ sl3HasOrder sl3Delta243 (3^2*3) := by
  have exp (g : SL3C) (h : g ∈ sl3Delta243) : g^9 = 1 := by
    obtain ⟨j,hj,k,hk,rfl⟩ := sl3DeltaStep.2.2 g h
    by_cases z : j = 0
    · rw [z,pow_zero,mul_one]
      obtain ⟨a,b,c,e,u,v,w⟩ := hk
      apply Subtype.ext
      rw [SpecialLinearGroup.coe_pow,e,diagonal_pow,SpecialLinearGroup.coe_one,← diagonal_one]
      congr 1; funext i; fin_cases i <;> simp [u,v,w]
    rw [show 9 = 3*3 by decide,pow_mul,sl3NineCycle hk j (by omega) hj,one_pow]
  refine ⟨?_,by rw [sl3DeltaStep.1,sl3DiagNineCard]; decide,exp,?_⟩
  · rw [sl3CenterGen]
    apply le_trans _ (show sl3DiagNine ≤ sl3Delta243 from le_sup_left)
    apply zpowers_le.mpr
    have u : sl3Omega^9 = 1 := by rw [show 9 = 3*3 by decide,pow_mul,sl3Omega_cube,one_pow]
    refine ⟨sl3Omega,sl3Omega,sl3Omega,?_,u,u,u⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Z,diagonal]
  · rintro ⟨g,hg,e⟩
    have t := orderOf_dvd_iff_pow_eq_one.mpr (exp g hg)
    rw [e] at t
    contradiction

end
