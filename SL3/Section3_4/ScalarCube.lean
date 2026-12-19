import SL3.Common.Pair
import SL3.Section3_4.EightyOne

/-! pp.48, 50. スカラー倍と座標の巡回置換により定理43の U を復元する。
U は §3.3 と同じく ε, ε, εω を対角に持つ。 -/
open Subgroup Matrix
noncomputable section

def sl3ContainsU (G : Subgroup SL3C) : Prop := ∃ P, sl3U ∈ sl3Conjugate G P

theorem sl3RepeatCube {a b c : ℂ} (d : a*b*c = 1)
    (u : a^3 = sl3Omega^2) (v : b^3 = sl3Omega^2) (w : c^3 = sl3Omega^2) :
    a = b ∨ b = c ∨ c = a := by
  by_contra! h
  have q (x y : ℂ) (ne : x ≠ y) (e : x^3 = y^3) : x^2 + x*y + y^2 = 0 :=
    (mul_eq_zero.mp (show (x-y)*(x^2+x*y+y^2) = 0 by linear_combination e)).resolve_left
      (sub_ne_zero.mpr ne)
  have m := q a b h.1 (u.trans v.symm)
  have n := q a c (Ne.symm h.2.2) (u.trans w.symm)
  have t : a+b+c = 0 := (mul_eq_zero.mp (show (b-c)*(a+b+c) = 0 by
    linear_combination m - n)).resolve_left (sub_ne_zero.mpr h.2.1)
  have e : sl3Omega^2 = 1 := by linear_combination a*m - a*b*t + d - u
  have one : sl3Omega = 1 := by linear_combination sl3Omega_cube - sl3Omega*e
  exact (Complex.isPrimitiveRoot_exp 3 (by decide)).ne_one (by decide) one

theorem sl3NormalizeU {G : Subgroup SL3C} (z : sl3Center ≤ G) {g P : SL3C}
    (hg : g ∈ G) {a b : ℂ} (e : (P*g*P⁻¹).val = diagonal ![a,a,b])
    (p : a^3 = sl3Omega^2) : sl3ContainsU G := by
  have d := sl3NineDet e
  have na := left_ne_zero_of_mul_eq_one d
  have t : b = a*sl3Omega := by
    apply mul_left_cancel₀ na
    rw [d,← mul_assoc,← sq,← pow_succ,p,← pow_succ,sl3Omega_cube]
  let r := sl3Epsilon/a
  have ra : r*a = sl3Epsilon := div_mul_cancel₀ _ (left_ne_zero_of_mul na)
  have pr : r^3 = 1 := by
    unfold r
    rw [div_pow,sl3Epsilon_cube,← p,div_self (pow_ne_zero _ (left_ne_zero_of_mul na))]
  let R : SL3C := ⟨diagonal ![r,r,r],by
    simpa [det_diagonal,Fin.prod_univ_succ,pow_succ,mul_assoc] using pr⟩
  have sc : R ∈ sl3Center := sl3ScalarDiag (a:=![r,r,r]) rfl
    (by intro i; fin_cases i <;> rfl)
  refine ⟨P,R*g,G.mul_mem (z sc) hg,?_⟩
  change P*(R*g)*P⁻¹ = sl3U
  rw [← mul_assoc,mem_center_iff.mp sc P,mul_assoc R P g,mul_assoc R (P*g) P⁻¹]
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul,e,t,show R.val = diagonal ![r,r,r] from rfl,
    diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3U,diagonal,← mul_assoc,ra]

theorem sl3UOfScalarCube {G : Subgroup SL3C} [Finite G] (z : sl3Center ≤ G)
    (h : sl3ScalarCube G) : sl3ContainsU G := by
  obtain ⟨x,hx,sc,n⟩ := h
  rw [sl3CenterGen] at sc
  obtain ⟨j,hj,e⟩ := sl3PowerRange sl3RelZ3 sl3Z_ne sc
  obtain ⟨g,hg,p⟩ : ∃ g ∈ G, g^3 = sl3Z^2 := by
    interval_cases j
    · exact (n (e.symm.trans (pow_zero _))).elim
    · rw [pow_one] at e
      exact ⟨x^2,G.pow_mem hx _,by rw [← pow_mul,mul_comm,pow_mul,← e]⟩
    · exact ⟨x,hx,e.symm⟩
  have le : zpowers g ≤ G := zpowers_le.mpr hg
  have : Finite (zpowers g) := Finite.of_injective _ (Subgroup.inclusion_injective le)
  have c : ∀ a ∈ zpowers g, ∀ b ∈ zpowers g, a*b = b*a := by
    rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩
    exact ((Commute.refl g).zpow_left i |>.zpow_right k).eq
  obtain ⟨P,m⟩ := sl3SimultaneousDiagonal c
  obtain ⟨a,d⟩ := m _ (mem_zpowers g)
  have pow (i : Fin 3) : a i ^ 3 = sl3Omega ^ 2 := by
    have s : (P*g*P⁻¹)^3 = sl3Z^2 := by
      change (MulAut.conj P g)^3 = _
      rw [← map_pow,p,MulAut.conj_apply,mem_center_iff.mp (sl3Center.pow_mem sl3Z_center 2) P,
        mul_inv_cancel_right]
    have u := congrArg (fun k : SL3C => k.val i i) s
    simp only [SpecialLinearGroup.coe_pow,d,diagonal_pow,diagonal_apply_eq,Pi.pow_apply] at u
    rw [sq] at u
    fin_cases i <;> simpa [sl3Z,Matrix.mul_apply,Fin.sum_univ_succ,sq] using u
  have D : (P*g*P⁻¹).val = diagonal ![a 0,a 1,a 2] := by
    rw [d]; congr 1; funext i; fin_cases i <;> rfl
  rcases sl3RepeatCube (sl3NineDet D) (pow 0) (pow 1) (pow 2) with r|r|r
  · rw [← r] at D
    exact sl3NormalizeU z hg D (pow 0)
  · rw [← r] at D
    exact sl3NormalizeU z hg (sl3RotateDiagonal D) (pow 1)
  · rw [r] at D
    exact sl3NormalizeU z hg (sl3RotateDiagonal (sl3RotateDiagonal D)) (pow 0)

end
