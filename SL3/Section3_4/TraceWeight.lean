import SL3.Section3_4.Characters
import SL3.Section3_4.Multipliers

/-! 自然表現の指標の直交関係と可換部分群への制限。 -/
open Matrix Subgroup Representation
noncomputable section
variable {G : Subgroup SL3C}

-- 指標と逆元での指標との積の実部。有限群ではトレースの絶対値の二乗に等しい。
def sl3TraceWeight (x : G) : ℝ := (x.val.val.trace * (x⁻¹).val.val.trace).re

-- 不変部分空間による既約性を表現の既約性に移す。
theorem sl3RepIrreducible (h : ¬ sl3Reducible G) :
    (sl3Rep G.subtype).IsIrreducible := by
  apply (isSimpleOrder_iff _).mpr
  refine ⟨⟨⊥,⊤,fun e => ?_⟩,?_⟩
  · exact bot_ne_top (α:=Submodule ℂ Vec3C) (congrArg Subrepresentation.toSubmodule e)
  intro W
  by_contra! bad
  apply h
  refine ⟨W.toSubmodule,fun e => bad.1 (Subrepresentation.toSubmodule_injective e),
    fun e => bad.2 (Subrepresentation.toSubmodule_injective e),?_⟩
  intro g hg v hv
  exact W.apply_mem_toSubmodule ⟨g,hg⟩ hv

-- 指標の直交関係により、既約群での重みの総和は群の位数に一致する。
theorem sl3TraceTotal [Fintype G] (h : ¬ sl3Reducible G) :
    ∑ x : G, sl3TraceWeight x = (Nat.card G : ℝ) := by
  classical
  let ρ := sl3Rep G.subtype
  let := invertibleOfNonzero (show (Nat.card G : ℂ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
  have : ρ.IsIrreducible := sl3RepIrreducible h
  have t := char_orthonormal ρ ρ
  rw [ite_eq_left (show Nonempty (ρ.Equiv ρ) from ⟨Representation.Equiv.refl ρ⟩)] at t
  have t := congrArg (fun z : ℂ => (Nat.card G : ℂ)*z) t
  rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast Nat.card_pos.ne' : (Nat.card G : ℂ) ≠ 0),one_mul,mul_one] at t
  have tr (g : G) : ρ.character g = g.val.val.trace := Matrix.trace_toLin'_eq _
  simpa only [Complex.re_sum,tr,Complex.natCast_re,sl3TraceWeight] using congrArg Complex.re t

variable [Finite G]

-- 三つの一次指標の値が一致すれば、同時対角化した行列はスカラーになる。
theorem sl3TraceSplitScalar (P : Subgroup G) [IsMulCommutative P] :
    ∃ χ : Fin 3 → P →* ℂ, (∀ x : P, (∀ i, χ i x = χ 0 x) → x.val.val ∈ sl3Center) ∧
      ∀ x : P, x.val.val.val.trace = ∑ i, χ i x := by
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
  let χ (i : Fin 3) : P →* ℂ := {
    toFun x := a x i
    map_one' := congrFun one i
    map_mul' x y := congrFun (mul x y) i }
  refine ⟨χ,?_,?_⟩
  · intro x h
    have m := sl3ScalarDiag (diag x) h
    have v : A⁻¹*(A*x.val.val*A⁻¹)*A ∈ sl3Center := by
      change A⁻¹*f x*A ∈ sl3Center
      rw [mem_center_iff.mp m A⁻¹,mul_assoc,inv_mul_cancel,mul_one]; exact m
    simpa [mul_assoc] using v
  intro x
  have t := congrArg Matrix.trace (diag x)
  change (A*x.val.val*A⁻¹).val.trace = _ at t
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,trace_mul_cycle,
    ← SpecialLinearGroup.coe_mul,inv_mul_cancel,SpecialLinearGroup.coe_one,one_mul,trace_diagonal] at t
  exact t

-- 可換部分群上ではトレースは三つの一次指標の和である。
theorem sl3TraceSplit (P : Subgroup G) [IsMulCommutative P] :
    ∃ χ : Fin 3 → P →* ℂ, ∀ x : P, x.val.val.val.trace = ∑ i, χ i x := by
  obtain ⟨χ,_,t⟩ := sl3TraceSplitScalar P
  exact ⟨χ,t⟩

-- 有限群の各元に対して重みは0以上9以下である。
theorem sl3TraceRange (x : G) : 0 ≤ sl3TraceWeight x ∧ sl3TraceWeight x ≤ 9 := by
  let P := zpowers x
  have : IsCyclic P := isCyclic_zpowers _
  let y : P := ⟨x,mem_zpowers _⟩
  obtain ⟨χ,t⟩ := sl3TraceSplit P
  have n (i : Fin 3) : ‖χ i y‖ = 1 := IsOfFinOrder.norm_eq_one (by
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf y,orderOf_pos y,by rw [← map_pow,pow_orderOf_eq_one,map_one]⟩)
  have inv (i : Fin 3) : χ i y⁻¹ = starRingEnd ℂ (χ i y) := by
    rw [← Complex.inv_eq_conj (n i)]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul,inv_mul_cancel,map_one])
  have b : ‖∑ i, χ i y‖ ≤ 3 := (norm_sum_le _ _).trans (by simp [n])
  change 0 ≤ (y.val.val.val.trace * (y⁻¹).val.val.val.trace).re ∧
    (y.val.val.val.trace * (y⁻¹).val.val.val.trace).re ≤ 9
  simp only [t,inv,← map_sum,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  exact ⟨sq_nonneg _,by nlinarith [norm_nonneg (∑ i, χ i y)]⟩

-- 異なる一次指標の内積は零である。
theorem sl3TracePairZero {A : Type} [Group A] [Fintype A] (f g : A →* ℂ)
    (e : f ≠ g) : ∑ x : A, (f x * g x⁻¹).re = 0 := by
  have t : ∃ y, f y * g y⁻¹ ≠ 1 := by
    by_contra! h
    apply e
    ext y
    calc
      f y = f y * (g y⁻¹*g y) := by rw [← map_mul,inv_mul_cancel,map_one,mul_one]
      _ = g y := by rw [← mul_assoc,h,one_mul]
  obtain ⟨y,hy⟩ := t
  let F := fun x : A => f x * g x⁻¹
  have m : (f y * g y⁻¹) * (∑ x, F x) = ∑ x, F x := by
    rw [Finset.mul_sum,← Equiv.sum_comp (Equiv.mulLeft y) F]
    apply Finset.sum_congr rfl
    intro x _
    change _ = F (y*x)
    simp only [F,map_mul,_root_.mul_inv_rev]
    ring
  have z : ∑ x, F x = 0 := by
    by_contra nz
    exact hy (mul_right_cancel₀ nz (m.trans (one_mul _).symm))
  have u := congrArg Complex.re z
  rw [Complex.re_sum,Complex.zero_re] at u
  exact u

-- 一次指標の内積は非負であり、同じ指標同士なら群の位数に等しい。
theorem sl3TracePair {A : Type} [Group A] [Fintype A] (f g : A →* ℂ) :
    0 ≤ ∑ x : A, (f x * g x⁻¹).re ∧
    (f = g → ∑ x : A, (f x * g x⁻¹).re = (Nat.card A : ℝ)) := by
  by_cases e : f = g
  · subst g
    have h (x : A) : f x * f x⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    simp only [h,Complex.one_re]; simp [Nat.card_eq_fintype_card]
  exact ⟨(sl3TracePairZero f g e).symm.le,fun eq => (e eq).elim⟩

-- 可換部分群では三つの一次指標の対角項だけで重みの平均が3以上となる。
theorem sl3AbelianTrace (P : Subgroup G) [IsMulCommutative P] [Fintype P] :
    3 * (Nat.card P : ℝ) ≤ ∑ x : P, sl3TraceWeight x.val := by
  obtain ⟨χ,t⟩ := sl3TraceSplit P
  let F := fun (i j : Fin 3) (x : P) => (χ i x * χ j x⁻¹).re
  have e (x : P) : sl3TraceWeight x.val = ∑ i, ∑ j, F i j x := by
    change (x.val.val.val.trace * (x⁻¹).val.val.val.trace).re = _
    simp only [t,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,F]
    rw [Finset.sum_comm]
  simp_rw [e]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : Fin 3, (Nat.card P : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_comm,← (sl3TracePair (χ i) (χ i)).2 rfl]
      exact Finset.single_le_sum (f:=fun j => ∑ x, F i j x)
        (fun j _ => (sl3TracePair (χ i) (χ j)).1) (Finset.mem_univ i)
end
