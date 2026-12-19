import SL3.Section3_5.ValentinerTrace

/-! V を反転する元の行列。座標 a, b はそれぞれ x, Vx の左上成分の3倍。 -/
open Matrix Subgroup
noncomputable section
namespace SL3Val

def M (a b h : ℂ) : Mat3C :=
  !![a/3,(-a-sl3Den*b)/6,(-a-sl3Den*b)/6;
    (-a+sl3Den*b)/6,(-a+3*h)/6,(-a-3*h)/6;
    (-a+sl3Den*b)/6,(-a-3*h)/6,(-a+3*h)/6]

theorem frame {x : SL3C} (c : Commute x sl3MinusSwap)
    (n : x*sl3V = sl3MinusSwap*sl3V*x) : ∃ a b h, x.val = M a b h := by
  have q := congrArg Subtype.val c.eq
  simp only [SpecialLinearGroup.coe_mul] at q
  have e (i j : Fin 3) := congrFun (congrFun q i) j
  have i := e 0 1
  have j := e 1 0
  have k := e 1 1
  have l := e 1 2
  simp only [Matrix.mul_apply,Fin.sum_univ_succ,sl3MinusSwap,sl3Q] at i j k l
  simp at i j k l
  have v := congrArg Subtype.val n
  simp only [SpecialLinearGroup.coe_mul] at v
  rw [sl3V,mul_smul_comm,mul_smul_comm,smul_mul_assoc] at v
  have w := smul_right_injective Mat3C (inv_ne_zero sl3Den_ne) v
  have u := congrFun (congrFun w 0) 0
  have t := congrFun (congrFun w 0) 1
  simp only [Matrix.mul_apply,Fin.sum_univ_succ,sl3MinusSwap,sl3Q,sl3Fourier] at u t
  simp at u t
  refine ⟨3*x.val 0 0, (3*x.val 0 0 + 6*x.val 1 0)/sl3Den, x.val 1 1-x.val 1 2,?_⟩
  have d : sl3Omega^2 = -1-sl3Omega := by linear_combination sl3Omega_sum
  rw [d] at t
  have f : x.val 0 1 = -x.val 0 0-x.val 1 0 := by grind
  have g : x.val 1 1 + x.val 1 2 = -x.val 0 0 := by grind
  ext r s
  fin_cases r <;> fin_cases s <;> simp [M,mul_div_cancel₀ _ sl3Den_ne] <;> grind

theorem om : sl3Omega = (sl3Den-1)/2 := by
  unfold sl3Den
  linear_combination sl3Omega_sum/2

theorem om2 : sl3Omega^2 = (-sl3Den-1)/2 := by
  unfold sl3Den
  linear_combination sl3Omega_sum/2

set_option maxHeartbeats 1000000

theorem rotate {x : SL3C} {a b h : ℂ} (e : x.val = M a b h) :
    (sl3V*x).val = M b (-a) h := by
  rw [SpecialLinearGroup.coe_mul,e,sl3V,smul_mul_assoc,inv_smul_eq_iff₀ sl3Den_ne]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sl3Fourier,Matrix.mul_apply,Fin.sum_univ_succ,M] <;>
    simp only [om] <;> simp <;> ring_nf <;> simp [sl3Den_sq,show sl3Den^3 = -3*sl3Den by rw [pow_succ,sl3Den_sq]] <;> ring

theorem flip {x : SL3C} {a b h : ℂ} (e : x.val = M a b h) :
    (sl3MinusSwap*x).val = M (-a) (-b) h := by
  rw [← sl3V_sq,sq,mul_assoc]
  exact rotate (rotate e)

theorem traceS {x : SL3C} {a b h : ℂ} (e : x.val = M a b h) :
    sl3Tr (sl3S*x) = (a-h)/2 := by
  rw [sl3Tr,SpecialLinearGroup.coe_mul,e]
  simp [M,sl3S,trace,Fin.sum_univ_succ]
  linear_combination ((-a+3*h)/6)*sl3Omega_sum

theorem norm {x : SL3C} {a b h : ℂ} (e : x.val = M a b h) :
    a^2+b^2 = 6*(x^2).val 0 0 ∧ h*(a^2+b^2) = -6 := by
  have d := x.property
  rw [e,det_fin_three] at d
  constructor
  · rw [sq x,SpecialLinearGroup.coe_mul,e,Matrix.mul_apply]
    simp [M,Fin.sum_univ_succ]
    linear_combination b^2/3*sl3Den_sq
  · simp [M] at d
    linear_combination -6*d + h*b^2/3*sl3Den_sq

theorem invS {x : SL3C} {a b h : ℂ} (e : x.val = M a b h) :
    sl3Tr (sl3S*x)⁻¹ = sl3Tr (sl3S*x⁻¹) := by
  rw [_root_.mul_inv_rev,show sl3S⁻¹ = sl3S^2 from
    (eq_inv_of_mul_eq_one_left (by rw [← pow_succ,sl3RelS3])).symm]
  have q : x.val.adjugate 1 1 = x.val.adjugate 2 2 := by
    rw [e,adjugate_fin_three]
    simp [M]
  unfold sl3Tr
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,trace_mul_comm,
    SpecialLinearGroup.coe_pow,sq]
  change _ = (sl3S.val * x.val.adjugate).trace
  simp only [SpecialLinearGroup.coe_inv]
  simp [sl3S,trace,Fin.sum_univ_succ,vecMul,dotProduct,q]
  linear_combination sl3Omega*x.val.adjugate 2 2*sl3Omega_cube

theorem realCoord {H : Subgroup SL3C} (card : Nat.card H = 1080) (le : sl3E ≤ H)
    {x : SL3C} (hx : x ∈ H) {a b : ℂ} (e : x.val = M a b (-1)) (s : x^2 = 1) :
    a^2 = 1 ∨ a^2 = 5 ∨ a^2 = 9 := by
  have sm := le (show sl3S ∈ sl3E from subset_closure (by simp))
  have qm := H.pow_mem (le sl3V_mem) 2
  rw [sl3V_sq] at qm
  have i : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by rw [← sq,s])
  have j : (sl3MinusSwap*x)⁻¹ = sl3MinusSwap*x := by
    rw [_root_.mul_inv_rev,i,show sl3MinusSwap⁻¹ = sl3MinusSwap from
      inv_eq_of_mul_eq_one_right (by rw [← sq,sl3RelQ2])]
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,e]
    simp [M,sl3MinusSwap,sl3Q]
  have t := pair card (H.mul_mem sm hx) (H.mul_mem sm (H.mul_mem qm hx))
    (s := 1) (by rw [traceS e,traceS (flip e)]; push_cast; ring)
  rw [invS e,invS (flip e),i,j,traceS e,traceS (flip e)] at t
  push_cast at t
  rw [show (-a - -1)/2 = 1-(a - -1)/2 by ring] at t
  have r := realRoots t
  rwa [show 2*((a - -1)/2)-1 = a by ring] at r

theorem imagCoord {H : Subgroup SL3C} (card : Nat.card H = 1080) (le : sl3E ≤ H)
    {x : SL3C} (hx : x ∈ H) {a b : ℂ} (e : x.val = M a b 1) (s : x^2 = sl3MinusSwap) :
    a^2 = -3 ∨ (a^2)^2 + 10*a^2 + 5 = 0 := by
  have sm := le (show sl3S ∈ sl3E from subset_closure (by simp))
  have i : x⁻¹ = sl3MinusSwap*x := inv_eq_of_mul_eq_one_left (by
    rw [mul_assoc,← sq,s,← sq,sl3RelQ2])
  have j : (sl3MinusSwap*x)⁻¹ = x := by rw [← i,inv_inv]
  have t := pair card (H.mul_mem sm hx) (H.mul_mem sm (H.mul_mem (s ▸ H.pow_mem hx 2) hx))
    (s := -1) (by rw [traceS e,traceS (flip e)]; push_cast; ring)
  rw [invS e,invS (flip e),j,i,traceS e,traceS (flip e)] at t
  push_cast at t
  rw [show (-a - 1)/2 = -1-(a - 1)/2 by ring] at t
  have r := imagRoots t
  rwa [show 2*((a - 1)/2)+1 = a by ring] at r

theorem shapes {H : Subgroup SL3C} (card : Nat.card H = 1080) (le : sl3E ≤ H)
    {x : SL3C} (hx : x ∈ H) (c : Commute x sl3MinusSwap)
    (n : x*sl3V = sl3MinusSwap*sl3V*x) (s : x^2 = 1 ∨ x^2 = sl3MinusSwap) :
    ∃ a b : ℂ, (x.val = M a b (-1) ∧ (a^2 = 1 ∧ b^2 = 5 ∨ a^2 = 5 ∧ b^2 = 1)) ∨
      (x.val = M a b 1 ∧ a^2 = -3 ∧ b^2 = -3) := by
  obtain ⟨a,b,h,e⟩ := frame c n
  have ⟨u,v⟩ := norm e
  have r : (sl3V*x)^2 = x^2 := by
    have t : sl3V*(sl3MinusSwap*sl3V) = 1 := by
      rw [← sl3V_sq,← pow_succ,← pow_succ',show 2+1+1 = 4 by decide,← sl3VOrder,pow_orderOf_eq_one]
    rw [sq,sq,mul_assoc,← mul_assoc x,n,← mul_assoc,← mul_assoc,t,one_mul]
  have mem := H.mul_mem (le sl3V_mem) hx
  refine ⟨a,b,?_⟩
  rcases s with s|s
  · rw [s,SpecialLinearGroup.coe_one,one_apply_eq,mul_one] at u
    rw [u] at v
    have hh : h = -1 := by linear_combination v/6
    subst h
    have p := realCoord card le hx e s
    have q := realCoord card le mem (rotate e) (r.trans s)
    exact .inl ⟨e,by grind⟩
  · rw [s,show sl3MinusSwap.val 0 0 = -1 from rfl] at u
    rw [u] at v
    have hh : h = 1 := by linear_combination -v/6
    subst h
    have p := imagCoord card le hx e s
    have q := imagCoord card le mem (rotate e) (r.trans s)
    refine .inr ⟨e,?_⟩
    rcases p with p|p
    · exact ⟨p,by linear_combination u - p⟩
    rcases q with q|q
    · exact ⟨by linear_combination u - q,q⟩
    have eq : a^2 = b^2 := by linear_combination (p-q-(a^2-b^2)*u)/4
    exact ⟨by linear_combination (u+eq)/2,by linear_combination (u-eq)/2⟩

end SL3Val
end
