import SL2.SU2.DoubleCover
import Mathlib.Tactic.LinearCombination

/-! 原典の命題16（pp. 14–15）。SU(2) の位数2の元は −I₂ に一致する。 -/

open Matrix

noncomputable section

/-- 行列式1の2次複素行列が単位行列と異なり、2乗して単位行列になれば −I₂ に等しい。 -/
theorem eq_neg_one_of_det_one_of_sq_eq_one (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : M.det = 1) (hsq : M * M = 1) (hne : M ≠ 1) : M = -1 := by
  set a := M 0 0 with ha_def
  set b := M 0 1 with hb_def
  set c := M 1 0 with hc_def
  set d := M 1 1 with hd_def
  have hd : a * d - b * c = 1 := by rw [Matrix.det_fin_two] at hdet; exact hdet
  have e00 : a * a + b * c = 1 := by  -- M * M = 1 の (0, 0) 成分
    have := congrFun (congrFun hsq 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using this
  have e01 : a * b + b * d = 0 := by  -- M * M = 1 の (0, 1) 成分
    have := congrFun (congrFun hsq 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using this
  have e10 : c * a + d * c = 0 := by  -- M * M = 1 の (1, 0) 成分
    have := congrFun (congrFun hsq 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using this
  -- a + d = 0 だと det = -1 → ∵ d = -a, det = a * d - b * c = -a^2 - b * c = - (a^2 + b * c) = -1
  have hsum : a + d ≠ 0 := by
    intro h
    have h2 : (0 : ℂ) = 2 := by linear_combination hd + e00 - a * h
    norm_num at h2
  have hb : b = 0 := by
    rcases mul_eq_zero.1 (show b * (a + d) = 0 by linear_combination e01) with h | h
    · exact h
    · exact absurd h hsum
  have hc : c = 0 := by
    rcases mul_eq_zero.1 (show c * (a + d) = 0 by linear_combination e10) with h | h
    · exact h
    · exact absurd h hsum
  have haa : a * a = 1 := by rw [hb, hc] at e00; linear_combination e00
  have had : a * d = 1 := by rw [hb, hc] at hd; linear_combination hd
  have hda : d = a := by
    rcases mul_eq_zero.1 (show a * (d - a) = 0 by linear_combination had - haa) with h | h
    · exact absurd haa (by rw [h]; norm_num)
    · linear_combination h
  rcases mul_eq_zero.1 (show (a - 1) * (a + 1) = 0 by linear_combination haa) with h | h
  · -- `a = 1` だと M = 1 となるので矛盾
    refine absurd ?_ hne
    have ha : a = 1 := by linear_combination h
    rw [Matrix.eta_fin_two M, ← ha_def, ← hb_def, ← hc_def, ← hd_def, ha, hb, hc, hda, ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have ha : a = -1 := by linear_combination h
    rw [Matrix.eta_fin_two M, ← ha_def, ← hb_def, ← hc_def, ← hd_def, ha, hb, hc, hda, ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- U ∈ SU(2), order U = 2 ならば U = -I₂ -/
theorem prop16 (U : SU 2) (hU : orderOf U = 2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  have hsq : U ^ 2 = 1 := by
    have h := pow_orderOf_eq_one U
    rwa [hU] at h
  have hne : U ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hU
    exact absurd hU (by norm_num)
  have hdet : (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
  have hsq' : (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    have : ((U ^ 2 : SU 2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [hsq]; rfl
    simpa [pow_two] using this
  have hne' : (U : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1 := by
    intro h
    exact hne (Subtype.ext h)
  exact eq_neg_one_of_det_one_of_sq_eq_one _ hdet hsq' hne'


variable (G : Subgroup (SU 2))

/-- 原典 p. 14。定理15の被覆 π : SU(2) → SO(3) による像 G̅ = π(G)。 -/
def Subgroup.Gbar : Subgroup (SO 3) :=
  G.map su2ToSO3

theorem consequently [Finite G] :
    (minusI ∈ G → Nat.card G = 2 * Nat.card G.Gbar) ∧
    (minusI ∉ G → Nat.card G = Nat.card G.Gbar ∧
    Odd (Nat.card G) ∧ IsCyclic G) := by
  -- 定理15の被覆を G → G̅ に制限すると、核は G ∩ {±I₂} となる。
  let π := su2ToSO3.subgroupMap G  -- π : G → G̅
  have hker : π.ker = plusminusI.subgroupOf G := by  -- ker π = G ∩ {±I₂}
    rw [Subgroup.ker_subgroupMap, su2ToSO3_ker]  -- 一般に, 群準同型 f : A → B の部分群 H ≤ A に対して f.subgroupMap H の核は H ∩ ker f である。
  have hsurj : Function.Surjective π := su2ToSO3.subgroupMap_surjective G  -- π は全射
  constructor
  · intro h
    -- −I₂ ∈ G なら核は {±I₂} 全体。第一同型定理より |G| = 2|G̅|。
    have hle : plusminusI ≤ G := by simpa [plusminusI] using h  -- {±I₂} ≤ G
    have hne : minusI ≠ 1 := by  -- -I₂ ≠ I₂
      intro heq
      have h00 := congrArg (fun A : SU 2 => A.val 0 0) heq
      change (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at h00
      norm_num at h00
    have hord : orderOf minusI = 2 :=  -- -I₂ の位数は 2
      orderOf_eq_prime (by rw [pow_two, minusI_mul_minusI]) hne
    have hk : Nat.card π.ker = 2 := by  -- |ker π| = |G ∩ {±I₂}| = |±I₂| = 2
      rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
        plusminusI, ← Subgroup.zpowers_eq_closure, Nat.card_zpowers, hord]
    have e := QuotientGroup.quotientKerEquivOfSurjective π hsurj  -- 第一同型定理より G / ker π ≃ G̅
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker, Nat.card_congr e.toEquiv,
      hk, Nat.mul_comm]  -- |G| = |ker π| * |G / ker π| = 2 * |G̅|
    rfl
  · intro h
    -- −I₂ ∉ G なら核は自明なので、G と G̅ は同型。
    have hinj : Function.Injective π := by  -- π が単射, 核が自明
      rw [← MonoidHom.ker_eq_bot_iff, hker]  -- ker π = G ∩ {±I₂} = {1} = ⊥ なので単射
      apply eq_bot_iff.mpr
      intro A hA
      rcases (mem_plusminusI A.val).mp hA with h1 | hneg
      · exact Subgroup.mem_bot.mpr (Subtype.ext h1)
      · exact (h (hneg ▸ A.property)).elim
    let e : G ≃* G.Gbar := MulEquiv.ofBijective π ⟨hinj, hsurj⟩  -- G ≃ G̅, π : bijective
    -- 偶数位数なら Cauchy の定理で位数2の元を得るが、命題16に矛盾する。
    have hodd : Odd (Nat.card G) := by  -- 奇数位数であること
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro hdvd
      obtain ⟨A, hA⟩ := exists_prime_orderOf_dvd_card' 2 hdvd  -- コーシーの定理より、位数2の元 A ∈ G が存在する。
      have horder : orderOf A.val = 2 :=
        (orderOf_injective G.subtype G.subtype_injective A).trans hA  -- G.subtype_injective は G ≤ SU(2) なので、G の元の位数は SU(2) の元の位数と一致する。
      have heq : A.val = minusI := Subtype.ext (prop16 A.val horder)  -- prop16 より、A.val = -I₂
      exact h (heq ▸ A.property)
    refine ⟨Nat.card_congr e.toEquiv, hodd, ?_⟩
    -- SO(3) の有限部分群の分類後に示す。
    show IsCyclic G
    · sorry


end
