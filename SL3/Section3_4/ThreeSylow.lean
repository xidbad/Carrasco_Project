import SL3.Section3_4.CubeBound
import SL3.Section3_4.RegularSylow

/-! スカラー部分群が自明な場合のシロー3部分群とその交わり。 -/
open Subgroup Matrix MulAction
noncomputable section
variable {G : Subgroup SL3C} [Finite G]

-- スカラー部分群が自明なら位数3の元の中心化群は可換である。
omit [Finite G] in
theorem sl3ThreeCommute (z : sl3Scalars G = ⊥) {x a b : G}
    (o : orderOf x = 3) (u : Commute a x) (v : Commute b x) : Commute a b := by
  have ns : x.val ∉ sl3Center := by
    intro m
    have r : x ∈ sl3Scalars G := m
    rw [z,mem_bot] at r
    rw [r,orderOf_one] at o; contradiction
  have p : x.val^3 = 1 := congrArg G.subtype (orderOf_dvd_iff_pow_eq_one.mp o.dvd : x^3 = 1)
  exact Subtype.ext (sl3ThreeCentralizer p ns (u.map G.subtype) (v.map G.subtype)).eq

-- スカラー部分群が自明なら3部分群は可換である。
theorem sl3ThreeAbelian (z : sl3Scalars G = ⊥) (P : Subgroup G)
    (h : IsPGroup 3 P) : IsMulCommutative P := sl3RegularAbelian (p:=3) (sl3ThreeCommute z) P h

-- 同時対角化した最初の二つの固有値の比は忠実な指標になる。
-- 核に位数3の元があれば、行列式1より三つの固有値が一致する。
theorem sl3ThreeCyclic (z : sl3Scalars G = ⊥) (P : Subgroup G)
    (h : IsPGroup 3 P) : IsCyclic P := by
  have := sl3ThreeAbelian z P h
  let K := P.map G.subtype
  have : Finite K := Set.finite_coe_iff.mpr ((Set.toFinite (P : Set G)).image G.subtype)
  have c : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact congrArg (G.subtype.comp P.subtype) (mul_comm' (⟨a,ha⟩ : P) ⟨b,hb⟩)
  obtain ⟨A,u⟩ := sl3SimultaneousDiagonal c
  let f := (MulAut.conj A).toMonoidHom.comp (G.subtype.comp P.subtype)
  choose a ha using fun x : P => u _ (show G.subtype x.val ∈ K from mem_map_of_mem _ x.property)
  have diag (x : P) : (f x).val = diagonal (a x) := ha x
  have one : a 1 = fun _ => 1 := by
    have e := diag 1
    rw [map_one,SpecialLinearGroup.coe_one] at e
    funext i
    simpa using congrFun (congrFun e.symm i) i
  have mul (x y : P) : a (x*y) = a x * a y := by
    have e := diag (x*y)
    rw [map_mul,SpecialLinearGroup.coe_mul,diag,diag,diagonal_mul_diagonal] at e
    funext i
    simpa using congrFun (congrFun e.symm i) i
  let χ : P →* ℂ := {
    toFun x := a x 0 / a x 1
    map_one' := by simp [one]
    map_mul' x y := by rw [mul,Pi.mul_apply,Pi.mul_apply,mul_div_mul_comm] }
  apply isCyclic_of_injective_ringHom χ
  rw [← MonoidHom.ker_eq_bot_iff]
  by_contra bad
  have : Nontrivial χ.ker := Finite.one_lt_card_iff_nontrivial.mp
    (χ.ker.one_lt_card_iff_ne_bot.mpr bad)
  obtain ⟨x,o⟩ := sl3OrderPrimeIn (h.to_subgroup χ.ker)
  have e : a x.val 0 = a x.val 1 := (div_eq_one_iff_eq (by
    intro eq
    have t : a x.val 0 / a x.val 1 = 1 := x.property
    rw [eq,div_zero] at t; exact zero_ne_one t)).mp x.property
  have d := (f x.val).property
  rw [diag,det_diagonal] at d
  have t : a x.val 0 * a x.val 0 * a x.val 2 = 1 := by
    simpa [Fin.prod_univ_succ,← e,mul_assoc] using d
  have pow : a x.val 0 ^ 3 = 1 := by
    have r : x.val^3 = 1 := congrArg χ.ker.subtype (orderOf_dvd_iff_pow_eq_one.mp o.dvd : x^3 = 1)
    have s := congrArg Subtype.val (show (f x.val)^3 = 1 by rw [← map_pow,r,map_one])
    rw [SpecialLinearGroup.coe_pow,diag,diagonal_pow,SpecialLinearGroup.coe_one] at s
    simpa using congrFun (congrFun s 0) 0
  have b : a x.val 2 = a x.val 0 := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one t)
    (by rw [t,← sq,← pow_succ,pow])
  have sc := sl3ScalarDiag (diag x.val) (by intro i; fin_cases i <;> first | rfl | exact e.symm | exact b)
  have m : x.val.val ∈ sl3Scalars G := by
    change x.val.val.val ∈ sl3Center
    have r : A⁻¹*(f x.val)*A ∈ sl3Center := by
      rw [mem_center_iff.mp sc A⁻¹,mul_assoc,inv_mul_cancel,mul_one]; exact sc
    change A⁻¹*(A*x.val.val.val*A⁻¹)*A ∈ sl3Center at r
    simpa [mul_assoc] using r
  rw [z,mem_bot] at m
  have eq : x = 1 := Subtype.ext (Subtype.ext m)
  rw [eq,orderOf_one] at o; contradiction

-- シロー3部分群の個数は、その部分群の位数を法として1に合同である。
theorem sl3ThreeCount (z : sl3Scalars G = ⊥) (P : Sylow 3 G) :
    Nat.card P.toSubgroup ∣ Nat.card (Sylow 3 G) - 1 := sl3RegularCount (sl3ThreeCommute z) P
end
