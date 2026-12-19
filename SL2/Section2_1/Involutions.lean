import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.IntegralDomain
import SL2.Section2_1.QuaternionBasic
import SL2.Section2_1.DoubleCover

/-! 原典の命題16（pp. 14–15）。SU(2) の位数2の元は −I₂ に一致する。 -/

open Matrix Quaternion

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


/-- 非零の純虚四元数 q の中心化環は可換。 -/
lemma pureCentralizer_comm {q x y : ℍ[ℝ]} (hne : q ≠ 0) (hp : star q = -q)
    (hx : q * x = x * q) (hy : q * y = y * q) : x * y = y * x := by
  -- x + x* と (x - x*)q はともに実数なので y と可換。
  have h₁ : Commute (x + star x) y := by
    rw [self_add_star']
    exact coe_commutes _ _
  have h₂ : Commute ((x - star x) * q) y := by
    have h : (x - star x) * q = q * x + star (q * x) := by
      rw [star_mul, hp, mul_neg, sub_mul, hx, sub_eq_add_neg]
    rw [h, self_add_star']
    exact coe_commutes _ _
  have h₃ : Commute (x - star x) y := by
    apply mul_left_injective₀ hne
    change (x - star x) * y * q = y * (x - star x) * q
    rw [mul_assoc, ← hy, ← mul_assoc, h₂.eq, mul_assoc]
  have h := (h₁.add_left h₃).eq
  rw [add_add_sub_cancel, add_mul, mul_add] at h
  rw [← two_mul, ← two_mul] at h
  have htwo : (2 : ℍ[ℝ]) ≠ 0 := by
    intro he
    rw [← one_add_one_eq_two] at he
    have hr := congrArg (fun z : ℍ[ℝ] => z.re) he
    change (1 : ℝ) + 1 = 0 at hr
    norm_num at hr
  exact mul_left_cancel₀ htwo h


/-- 共通の非零な純虚四元数を固定する群は、その中心化環（整域）に埋め込める。 -/
lemma cyclic_of_fixed_pure {H : Type} [Group H] [Finite H] (f : H →* ℍ[ℝ])
    (hf : Function.Injective f) {q : ℍ[ℝ]} (hne : q ≠ 0) (hp : star q = -q)
    (hc : ∀ g, q * f g = f g * q) : IsCyclic H := by
  let R := Subring.centralizer ({q} : Set ℍ[ℝ])
  let _ : CommRing R := { R.toRing with
    mul_comm := fun x y => Subtype.ext (pureCentralizer_comm hne hp
      (Subring.mem_centralizer_iff.mp x.property q (Set.mem_singleton q))
      (Subring.mem_centralizer_iff.mp y.property q (Set.mem_singleton q))) }
  let φ : H →* R := f.codRestrict R (fun g => by
    rw [Subring.mem_centralizer_iff]
    simpa using hc g)
  exact isCyclic_of_injective_ringHom φ (fun _ _ h => hf (congrArg Subtype.val h))

-- 共役四元数を各虚数単位で両側から挟んだ3項の和を元の四元数とその共役で表す。
lemma basis_sum (a : ℍ[ℝ]) :
    qi * star a * qi + qj * star a * qj + qk * star a * qk = -(star a + a + a) := by
  apply Quaternion.ext <;> simp [qi, qj, qk]; ring

/-- 奇数位数の有限群が単位四元数群に埋め込めれば巡回群である。 -/
lemma odd_unit_cyclic {H : Type} [Group H] [Finite H] (f : H →* ℍ[ℝ])
    (hf : Function.Injective f) (hu : ∀ g, f g * star (f g) = 1)
    (hodd : Odd (Nat.card H)) : IsCyclic H := by
  classical
  rcases subsingleton_or_nontrivial H with h | h
  · exact isCyclic_of_subsingleton
  let _ := Fintype.ofFinite H
  -- 非自明な群では、左乗法で不変な総和は 0。
  have hs : ∑ g, f g = 0 := by
    obtain ⟨a, ha⟩ := exists_ne (1 : H)
    have he : f a * (∑ g, f g) = ∑ g, f g := by
      simpa only [Finset.mul_sum, Equiv.coe_mulLeft, map_mul] using
        Equiv.sum_comp (Equiv.mulLeft a) f
    by_contra hn
    exact ha (hf (by rw [map_one]; exact mul_right_cancel₀ hn (he.trans (one_mul _).symm)))
  -- 奇数位数なので g ↦ g² は全単射。
  have hs2 : ∑ g, f g ^ 2 = 0 := by
    simpa only [powCoprime_apply, map_pow] using
      ((powCoprime (G := H) (Nat.coprime_two_right.mpr hodd)).sum_comp f).trans hs
  let T (v : ℍ[ℝ]) := ∑ g, f g * v * star (f g)
  -- T(i)i + T(j)j + T(k)k = -|H| なので少なくとも一つの共役和は非零。
  have hT : ∃ v, star v = -v ∧ T v ≠ 0 := by
    by_contra! hn
    have he : T qi * qi + T qj * qj + T qk * qk = ∑ _g : H, (-1 : ℍ[ℝ]) := by
      unfold T
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      calc
        _ = ∑ g, -(1 + f g ^ 2 + f g ^ 2) := by
          apply Finset.sum_congr rfl
          intro g _
          have hb := congrArg (fun z => f g * z) (basis_sum (f g))
          simpa only [mul_add, mul_neg, ← mul_assoc, hu, pow_two] using hb
        _ = _ := by
          rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            hs2, add_zero, add_zero, Finset.sum_neg_distrib]
    rw [hn qi (by rw [star_eq_neg]; rfl), hn qj (by rw [star_eq_neg]; rfl),
      hn qk (by rw [star_eq_neg]; rfl)] at he
    have hzero : (Fintype.card H : ℍ[ℝ]) = 0 := by simpa using he
    have hr := congrArg (fun x : ℍ[ℝ] => x.re) hzero
    simp [Fintype.card_ne_zero] at hr
  -- 共役和 T(v) は純虚で、すべての f(a) による共役で不変。
  obtain ⟨v, hv, hn⟩ := hT
  apply cyclic_of_fixed_pure f hf hn
  · simp only [T, star_sum, star_mul, star_star, hv, neg_mul, mul_neg, mul_assoc,
      Finset.sum_neg_distrib]
  · intro a
    have he : f a * T v * star (f a) = T v := by
      simpa only [T, Finset.mul_sum, Finset.sum_mul, Equiv.coe_mulLeft, map_mul,
        star_mul, mul_assoc] using Equiv.sum_comp (Equiv.mulLeft a) (fun g => f g * v * star (f g))
    have hne : star (f a) ≠ 0 := by
      intro hz
      have := hu a
      rw [hz, mul_zero] at this
      exact zero_ne_one this
    apply mul_right_cancel₀ hne
    rw [he, mul_assoc, hu, mul_one]


variable (G : Subgroup (SU 2))


/-- 原典 p. 14。定理15の被覆 π : SU(2) → SO(3) による像 G̅ = π(G)。 -/
def Subgroup.Gbar : Subgroup (SO 3) :=
  G.map su2ToSO3

-- −I₂ を含む有限部分群は回転像の2倍の位数を持ち、含まなければ像と同じ奇数位数の巡回群になる。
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
    -- 命題13の同型で G を単位四元数群に埋め込む。
    apply odd_unit_cyclic (U.subtype.comp (fSU.comp G.subtype)) _ _ hodd
    · exact fun _ _ h => Subtype.ext (SU2_equiv_U.injective (Subtype.ext h))
    · intro g
      change (fSU g.val).val * star (fSU g.val).val = 1
      rw [Quaternion.self_mul_star, unitQuaternion_normSq, Quaternion.coe_one]


end
