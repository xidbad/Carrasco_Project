import SL2.Section2_2.Construction
import SL2.Section2_3.Cyclic

/-! 単位四元数による SU(2) の共役判定。 -/
open Quaternion MatrixGroups
noncomputable section
namespace Binary

-- SU(2) の元に対応する四元数を表す。
abbrev q (x : SU 2) := (fSU x).val
-- SU(2) の行列のトレースを対応する四元数の実部の2倍として定める。
def tr (x : SU 2) : ℝ := 2 * (q x).re

-- SU(2) の積を四元数の積に移す。
lemma qm (x y : SU 2) : q (x*y) = q x * q y := by unfold q; rw [map_mul]; rfl
-- SU(2) の逆元を四元数の共役に移す。
lemma qi' (x : SU 2) : q x⁻¹ = star (q x) := by unfold q; rw [map_inv]; rfl
-- 対応する四元数とその共役の積は 1 である。
lemma qu (x : SU 2) : q x * star (q x) = 1 := by
  rw [Quaternion.self_mul_star,unitQuaternion_normSq,Quaternion.coe_one]

-- 非零四元数を正規化し、二元を結ぶ積の等式を SU(2) 内の共役に移す。
lemma realize (p : ℍ[ℝ]) (hp : p ≠ 0) :
    ∃ c : SU 2, ∀ x y : SU 2, p * q x = q y * p → MulAut.conj c x = y := by
  have h : 0 < Quaternion.normSq p :=
    lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hp).symm
  let u : U := ⟨(Real.sqrt (Quaternion.normSq p))⁻¹ • p, mem_U_of_normSq (by
    rw [Quaternion.normSq_smul,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne'])⟩
  obtain ⟨c,hc⟩ := SU2_equiv_U.surjective u
  change fSU c = u at hc
  refine ⟨c,fun x y he => ?_⟩
  change c*x*c⁻¹ = y
  rw [mul_inv_eq_iff_eq_mul]
  apply SU2_equiv_U.injective
  apply Subtype.ext
  change q (c*x) = q (y*c)
  rw [qm,qm,show q c = u.val from congrArg Subtype.val hc]
  simp only [u,smul_mul_assoc,mul_smul_comm,he]

-- トレースが等しい SU(2) の二元は共役である。
lemma one_conj {x y : SU 2} (h : tr x = tr y) : ∃ c : SU 2, MulAut.conj c x = y := by
  by_cases same : q x = q y
  · exact ⟨1,by rw [map_one]; exact SU2_equiv_U.injective (Subtype.ext same)⟩
  let p (b : ℍ[ℝ]) := q y * b - b * star (q x)
  have ex : ∃ b, p b ≠ 0 := by
    by_contra! he
    have e : q y = star (q x) := by simpa [p,sub_eq_zero] using he 1
    have i := sub_eq_zero.mp (he qi)
    have j := sub_eq_zero.mp (he qj)
    rw [← e] at i j
    have hy : q y = ↑(q y).re := by
      have a := congrArg (fun z : ℍ[ℝ] => z.imK) j
      have b := congrArg (fun z : ℍ[ℝ] => z.imJ) i
      have c := congrArg (fun z : ℍ[ℝ] => z.imK) i
      simp [qi,qj] at a b c
      apply Quaternion.ext <;> simp <;> linarith
    have eq : q x = q y := by
      have := congrArg star e
      rw [star_star] at this
      rw [← this,hy]; simp
    exact same eq
  obtain ⟨b,hb⟩ := ex
  obtain ⟨c,hc⟩ := realize _ hb
  refine ⟨c,hc x y ?_⟩
  have e : q x + star (q x) = q y + star (q y) := by
    rw [self_add_star',self_add_star',show 2*(q x).re = 2*(q y).re from h]
  have k : star (q x) * q x = 1 := by
    rw [Quaternion.star_mul_self,unitQuaternion_normSq,Quaternion.coe_one]
  have r := congrArg (fun t => q y * (t * b)) e
  have s : (q x + star (q x)) * b = b * (q x + star (q x)) := by
    rw [self_add_star',Quaternion.coe_commutes]
  rw [s,mul_add,add_mul,mul_add,mul_add,← mul_assoc (q y) (star _),qu,one_mul] at r
  unfold p
  rw [sub_mul,mul_assoc b,k,mul_one,mul_sub,mul_assoc]
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [mul_assoc] using r)

-- 二元の積のトレースは積の順序を入れ替えても変わらない。
lemma cycle (x y : SU 2) : tr (x*y) = tr (y*x) := by
  simp only [tr,qm,Quaternion.re_mul]; ring

-- 共役によってトレースは変わらない。
lemma invariant (c x : SU 2) : tr (MulAut.conj c x) = tr x := by
  change tr (c*x*c⁻¹) = _
  rw [cycle,inv_mul_cancel_left]

/-- 第1の元 x を固定して純虚四元数 y を v に移す。
差 d = v − y と交換子 w = xy − yx はともに x の虚部と反可換なので、
積 dw は x と可換。非退化条件により w ≠ 0 が従う。 -/
lemma second {x y v : SU 2} (hy : tr y = 0) (hv : tr v = 0)
    (h : tr (x*y) = tr (x*v)) (hn : tr x ^ 2 + tr (x*y) ^ 2 ≠ 4) :
    ∃ c : SU 2, MulAut.conj c x = x ∧ MulAut.conj c y = v := by
  by_cases e : q y = q v
  · exact ⟨1,by simp,by rw [map_one]; exact SU2_equiv_U.injective (Subtype.ext e)⟩
  have sy := Quaternion.star_eq_neg.mpr (show (q y).re = 0 by unfold tr at hy; linarith)
  have sv := Quaternion.star_eq_neg.mpr (show (q v).re = 0 by unfold tr at hv; linarith)
  have yy : q y * q y = -1 := by simpa [sy] using congrArg Neg.neg (qu y)
  have vv : q v * q v = -1 := by simpa [sv] using congrArg Neg.neg (qu v)
  let d := q v - q y
  let w := q x * q y - q y * q x
  have hw : w ≠ 0 := by
    intro he
    have hc := sub_eq_zero.mp he
    have ha := self_add_star' (q (x*y))
    rw [qm,star_mul,sy,neg_mul, hc,← sub_eq_add_neg,← mul_sub] at ha
    have heq : q x - star (q x) = -(q y * ↑(tr (x*y))) := by
      rw [← show q y * (q x - star (q x)) = ↑(tr (x*y)) by
        unfold tr; rw [qm,hc]; exact ha,← mul_assoc,yy]; simp
    have hs := congrArg Quaternion.normSq heq
    rw [Quaternion.normSq_neg,map_mul,unitQuaternion_normSq,one_mul] at hs
    simp [Quaternion.normSq_def',tr] at hs
    apply hn
    have hh := unitQuaternion_coordinate_equation (fSU x)
    simp only [tr,q] at hs ⊢
    nlinarith
  have dx : d * star (q x) = q x * d := by
    have hs := self_add_star' (q (x*y))
    have ht := self_add_star' (q (x*v))
    rw [show 2*(q (x*y)).re = 2*(q (x*v)).re from h] at hs
    have he := hs.trans ht.symm
    simp only [qm,star_mul,sv,sy,neg_mul] at he
    unfold d
    rw [sub_mul,mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,← sub_eq_sub_iff_add_eq_add]; simpa [sub_eq_add_neg,add_comm] using he)
  have wx : w * q x = star (q x) * w := by
    have hx := self_add_star' (q x)
    have hs : (q x + star (q x))*q y = q y*(q x + star (q x)) := by
      rw [hx,Quaternion.coe_commutes]
    have k : star (q x) * q x = 1 := by
      rw [Quaternion.star_mul_self,unitQuaternion_normSq,Quaternion.coe_one]
    have hw' : w = q y * star (q x) - star (q x) * q y := by
      rw [add_mul,mul_add] at hs
      exact sub_eq_sub_iff_add_eq_add.mpr (hs.trans (add_comm _ _))
    conv => lhs; rw [hw']
    unfold w
    rw [sub_mul,mul_assoc,k,mul_one,mul_sub,← mul_assoc,k,one_mul,mul_assoc]
  have dy : d * q y = -(q v * d) := by
    unfold d; rw [sub_mul,mul_sub,yy,vv]; abel
  have wy : w * q y = -(q y * w) := by
    unfold w; rw [sub_mul,mul_assoc,yy,mul_sub,← mul_assoc (q y) (q y),yy,mul_assoc]; simp [sub_eq_add_neg]
  obtain ⟨c,hc⟩ := realize (d*w) (mul_ne_zero (sub_ne_zero.mpr (Ne.symm e)) hw)
  exact ⟨c,hc _ _ (by rw [mul_assoc,wx,← mul_assoc,dx,mul_assoc]),
    hc _ _ (by rw [mul_assoc,wy,mul_neg,← mul_assoc,dy,neg_mul,neg_neg,mul_assoc])⟩

/-- 第2の元のトレースが零の場合の同時共役判定。 -/
theorem pair {x y u v : SU 2} (hx : tr x = tr u) (hy : tr y = 0) (hv : tr v = 0)
    (h : tr (x*y) = tr (u*v)) (hn : tr u ^ 2 + tr (u*v) ^ 2 ≠ 4) :
    ∃ c : SU 2, MulAut.conj c x = u ∧ MulAut.conj c y = v := by
  obtain ⟨b,hb⟩ := one_conj hx
  have ht : tr (u * MulAut.conj b y) = tr (u*v) := by
    rw [← hb,← map_mul,invariant,h,hb]
  obtain ⟨a,ha,hv'⟩ := second ((invariant b y).trans hy) hv ht (by rw [ht]; exact hn)
  exact ⟨a*b,by rw [map_mul,MulAut.mul_apply,hb,ha],by rw [map_mul,MulAut.mul_apply,hv']⟩

-- SU(2) の有限巡回部分群を同じ位数の標準対角部分群に共役で移す。
theorem cyclic (P : Subgroup (SU 2)) [Finite P] [IsCyclic P] :
    ∃ c : SU 2, P.map (MulAut.conj c).toMonoidHom = Cn (Nat.card P) := by
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic P)
  have hp : Subgroup.zpowers g.val = P := by
    simpa [MonoidHom.map_zpowers,Subgroup.map_top,Subgroup.range_subtype] using congrArg (Subgroup.map P.subtype) hg
  let z := Circle.exp (Real.arccos (q g.val).re)
  have he : tr g.val = tr (diagHom z) := by
    change 2*(q g.val).re = 2*(z : ℂ).re
    have b : (q g.val).re ^ 2 ≤ 1 := by
      have t := unitQuaternion_coordinate_equation (fSU g.val)
      unfold q; nlinarith [sq_nonneg (fSU g.val).val.imI,sq_nonneg (fSU g.val).val.imJ,
        sq_nonneg (fSU g.val).val.imK]
    rw [show (z : ℂ) = _ from Circle.coe_exp _,Complex.exp_ofReal_mul_I_re,
      Real.cos_arccos (by nlinarith) (by nlinarith)]
  obtain ⟨c,hc⟩ := one_conj he
  have hm : P.map (MulAut.conj c).toMonoidHom = Subgroup.zpowers (diagHom z) := by
    rw [← hp,MonoidHom.map_zpowers,← hc]; rfl
  have ho : orderOf z = Nat.card P := by
    rw [← orderOf_injective diagHom diagHom_injective,← Nat.card_zpowers,← hm,
      Subgroup.card_map_of_injective (MulAut.conj c).injective]
  refine ⟨c,hm.trans (zpowers_diag_primitive_eq_Cn Nat.card_pos.ne' z ?_)⟩
  rw [← ho]
  apply (IsPrimitiveRoot.iff (by rw [ho]; exact Nat.card_pos)).mpr
  have eq (k : ℕ) : (z : ℂ)^k = 1 ↔ z^k = 1 := by rw [← Circle.coe_pow]; exact ⟨fun h => Circle.ext h,fun h => by rw [h]; rfl⟩
  exact ⟨(eq _).mpr (pow_orderOf_eq_one _),fun k hk hl h =>
    Nat.not_dvd_of_pos_of_lt hk hl (orderOf_dvd_of_pow_eq_one ((eq k).mp h))⟩

end Binary
end
