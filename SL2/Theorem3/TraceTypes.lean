import SL2.Theorem3.Conjugacy
import SL2.Section2_7.GoldenRatio

/-! 極の安定化群の位数から、生成元のトレースを決定する。 -/
open Quaternion MatrixGroups MulAction
noncomputable section
namespace Binary

-- −I₂ を掛けるとトレースの符号が反転する。
lemma negTr (x : SU 2) : tr (minusI*x) = -tr x := by
  have h : q minusI = -1 := congrArg Subtype.val fSU_minusI
  simp [tr,qm,h]

-- SU(2) の元と逆元のトレースは等しい。
lemma invTr (x : SU 2) : tr x⁻¹ = tr x := by simp [tr,qi']

-- xy と x⁻¹y のトレースの和は x と y のトレースの積に等しい。
lemma skein (x y : SU 2) : tr (x*y) + tr (x⁻¹*y) = tr x * tr y := by
  simp only [tr,qm,qi',Quaternion.re_mul,Quaternion.re_star,Quaternion.imI_star,
    Quaternion.imJ_star,Quaternion.imK_star]
  ring

-- 二乗のトレースはトレースの二乗から 2 を引いた値になる。
lemma square (x : SU 2) : tr (x*x) = tr x ^ 2 - 2 := by
  have h := skein x x
  rw [inv_mul_cancel,show tr 1 = 2 by simp [tr,q]] at h
  linarith

-- 回転像が恒等元でなければトレースの二乗は 4 にならない。
lemma nonscalar {x : SU 2} (hx : su2ToSO3 x ≠ 1) : tr x ^ 2 ≠ 4 := by
  intro he
  apply hx
  have h := unitQuaternion_coordinate_equation (fSU x)
  change (q x).re ^ 2 + _ = 1 at h
  unfold tr at he
  have r : q x = ↑(q x).re := by
    have hh : (q x).imI ^2 + (q x).imJ ^2 + (q x).imK ^2 = 0 := by
      unfold q at *; nlinarith
    apply Quaternion.ext <;> simp <;>
      nlinarith [sq_nonneg (q x).imI,sq_nonneg (q x).imJ,sq_nonneg (q x).imK]
  apply (kernel_iff _).mpr
  rcases sq_eq_one_iff.mp (show (q x).re ^ 2 = 1 by linarith) with a|a
  · left
    apply SU2_equiv_U.injective
    apply Subtype.ext
    change q x = q 1
    rw [r,a]; simp [q]
  · right
    apply SU2_equiv_U.injective
    apply Subtype.ext
    change q x = q minusI
    rw [r,a,show q minusI = -1 from congrArg Subtype.val fSU_minusI]; simp

-- 多面体型で許される非恒等回転の持ち上げのトレースを列挙する。
def Values (m : ℕ) (t : ℝ) : Prop :=
  t = 0 ∨ t = 1 ∨ t = -1 ∨
  (m = 4 ∧ (t = √2 ∨ t = -√2)) ∨
  (m = 5 ∧ (t = BI120_φ ∨ t = -BI120_φ ∨ t = BI120_φ-1 ∨ t = 1-BI120_φ))

/-- 回転の k 乗が恒等なら持ち上げの k 乗は ±1。
したがって k+1 乗と k−1 乗のトレースが等しく、漸化式から候補を絞れる。 -/
lemma tracePower (x : SU 2) (hx : su2ToSO3 x ≠ 1) :
    ((su2ToSO3 x)^2 = 1 → tr x = 0) ∧
    ((su2ToSO3 x)^3 = 1 → tr x = 1 ∨ tr x = -1) ∧
    ((su2ToSO3 x)^4 = 1 → tr x = 0 ∨ tr x = √2 ∨ tr x = -√2) ∧
    ((su2ToSO3 x)^5 = 1 → tr x = BI120_φ ∨ tr x = -BI120_φ ∨
      tr x = BI120_φ-1 ∨ tr x = 1-BI120_φ) := by
  have eq (k : ℕ) (hk : (su2ToSO3 x)^k = 1) : tr (x*x^k) = tr (x⁻¹*x^k) := by
    rw [← map_pow] at hk
    rw [cycle,cycle x⁻¹]
    rcases (kernel_iff _).mp hk with h|h
    · rw [h,one_mul,one_mul,invTr]
    · rw [h,negTr,negTr,invTr]
  have recu (k : ℕ) : tr (x*x^(k+1)) = tr x * tr (x*x^k) - tr (x^k) := by
    rw [pow_succ',← skein,inv_mul_cancel_left,add_sub_cancel_right]
  have h2 : tr (x*x^1) = tr x^2 - 2 := by rw [pow_one,square]
  have h3 : tr (x*x^2) = tr x^3 - 3*tr x := by
    rw [recu 1,h2,pow_one]; ring
  have h4 : tr (x*x^3) = tr x^4 - 4*tr x^2 + 2 := by
    rw [recu 2,h3,sq x,square]; ring
  have h5 : tr (x*x^4) = tr x^5 - 5*tr x^3 + 5*tr x := by
    rw [recu 3,h4,pow_succ' x 2,h3]; ring
  have h6 : tr (x*x^5) = tr x^6 - 6*tr x^4 + 9*tr x^2 - 2 := by
    rw [recu 4,h5,pow_succ' x 3,h4]; ring
  have cancel {t : ℝ} (h : (tr x^2 - 4)*t = 0) := (mul_eq_zero.mp h).resolve_left
    (sub_ne_zero.mpr (nonscalar hx))
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have e := eq 2 h
    rw [h3,pow_succ' x 1,inv_mul_cancel_left,pow_one] at e
    apply cancel; linarith
  · have e := eq 3 h
    rw [h4,pow_succ' x 2,inv_mul_cancel_left,sq x,square] at e
    apply sq_eq_one_iff.mp; apply sub_eq_zero.mp; apply cancel; linarith
  · have e := eq 4 h
    rw [h5,pow_succ' x 3,inv_mul_cancel_left,pow_succ' x 2,h3] at e
    have r : tr x * (tr x^2 - 2) = 0 := cancel (by linarith)
    rw [← Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq_sub_sq] at r
    simpa only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,or_comm,or_left_comm,or_assoc] using r
  · have e := eq 5 h
    rw [h6,pow_succ' x 4,inv_mul_cancel_left,pow_succ' x 3,h4] at e
    have r : tr x^4 - 3*tr x^2 + 1 = 0 := cancel (by linarith)
    have a : (tr x - BI120_φ)*(tr x - (1-BI120_φ)) = tr x^2 - tr x - 1 := by
      nlinarith [gold_sq]
    have b : (tr x + BI120_φ)*(tr x - (BI120_φ-1)) = tr x^2 + tr x - 1 := by
      nlinarith [gold_sq]
    have f : (tr x - BI120_φ)*(tr x - (1-BI120_φ)) *
        ((tr x + BI120_φ)*(tr x - (BI120_φ-1))) = 0 := by rw [a,b]; linarith
    simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at f
    rcases f with (h|h)|(h|h)
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))

-- 安定化群の位数 m に対して標準生成元のトレース 2 cos(π/m) を定める。
def angle (m : ℕ) : ℝ := 2 * Real.cos (Real.pi / m)

-- 位数 2m の標準対角生成元のトレースを余弦で表す。
lemma gen_tr (m : ℕ) : tr (gen (2*m)) = angle m := by
  change 2 * (↑(Circle.exp (2 * Real.pi / ↑(2*m))) : ℂ).re = _
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  unfold angle; push_cast; ring_nf

-- m = 3 のときのトレースは 1 である。
lemma a3 : angle 3 = 1 := by norm_num [angle,Real.cos_pi_div_three]
-- m = 4 のときのトレースは √2 である。
lemma a4 : angle 4 = √2 := by norm_num [angle,Real.cos_pi_div_four]; ring
-- m = 5 のときのトレースは黄金比に等しい。
lemma a5 : angle 5 = BI120_φ := by norm_num [angle,Real.cos_pi_div_five,BI120_φ]; ring

-- 黄金比が 1.6 と 1.7 の間にあることを示す。
lemma goldBounds : 1.6 < BI120_φ ∧ BI120_φ < 1.7 := by
  unfold BI120_φ
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ)]

-- 許される二つのトレースの和が所定の値なら、一方が零か、二十面体型で一方が 1 になる。
set_option maxHeartbeats 600000 in
lemma alternatives {m : ℕ} (hm : m = 3 ∨ m = 4 ∨ m = 5) {s t : ℝ}
    (hs : Values m s) (ht : Values m t) (he : s+t = angle m) :
    s = 0 ∨ t = 0 ∨ (m = 5 ∧ (s = 1 ∨ t = 1)) := by
  have h2 : 1.4 < √2 ∧ √2 < 1.5 := by
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  have h5 := goldBounds
  rcases hm with rfl|rfl|rfl
  · simp [Values,a3] at *
    grind
  · simp [Values,a4] at *
    grind
  · simp [Values,a5] at *
    by_contra! h
    rcases hs with hs|hs|hs|hs|hs|hs|hs <;> rcases ht with ht|ht|ht|ht|ht|ht|ht <;>
      first | exact h.1 hs | exact h.2.1 ht | exact h.2.2.1 hs | exact h.2.2.2 ht | linarith only [hs,ht,he,h5.1,h5.2]

/-- 二十面体型の残りの場合には x z x⁻¹ z を使う。 -/
lemma goldenPair (P : Subgroup (SU 2)) (x z : SU 2) (hx : x ∈ P) (hz : z ∈ P)
    (a : tr x = BI120_φ) (b : tr z = 1) (e : tr (x*z) = 1) :
    ∃ y ∈ P, tr y = 0 ∧ tr (x*y) = 1 := by
  have h := skein x z
  rw [a,b,e] at h
  let y := x*z*(x⁻¹*z)
  have u : tr ((x*z)⁻¹*(x⁻¹*z)) = tr (x*x) := by
    rw [show (x*z)⁻¹*(x⁻¹*z) = MulAut.conj z⁻¹ (x*x)⁻¹ by
      simp [mul_assoc],invariant,invTr]
  have v := skein (x*z) (x⁻¹*z)
  rw [u,square,a,e] at v
  have hy : tr y = 0 := by unfold y; linarith [gold_sq]
  have k := skein z (x⁻¹*z)
  rw [show z⁻¹*(x⁻¹*z) = MulAut.conj z⁻¹ x⁻¹ by simp [mul_assoc],
    invariant,invTr,a,b] at k
  have w := skein x y
  rw [show x⁻¹*y = z*(x⁻¹*z) by unfold y; group,hy] at w
  exact ⟨y,P.mul_mem (P.mul_mem hx hz) (P.mul_mem (P.inv_mem hx) hz),hy,by linarith⟩

-- トレースの候補から第2元のトレースが零、積のトレースが 1 となる二元を選ぶ。
lemma selectPair {m : ℕ} (hm : m = 3 ∨ m = 4 ∨ m = 5)
    (P : Subgroup (SU 2)) (x z : SU 2) (hx : x ∈ P) (hz : z ∈ P)
    (a : tr x = angle m) (b : tr z = 1)
    (hs : Values m (tr (x*z))) (ht : Values m (tr (x⁻¹*z))) :
    ∃ u ∈ P, ∃ v ∈ P, tr u = angle m ∧ tr v = 0 ∧ tr (u*v) = 1 := by
  have he := skein x z
  rw [a,b,mul_one] at he
  suffices h : ∃ u ∈ P, tr u = angle m ∧ (∃ v ∈ P, tr v = 0 ∧ tr (u*v) = 1) by
    obtain ⟨u,hu,ha,v,hv,h⟩ := h
    exact ⟨u,hu,v,hv,ha,h⟩
  rcases alternatives hm hs ht he with s|t|⟨rfl,s|t⟩
  · refine ⟨x⁻¹,P.inv_mem hx,(invTr _).trans a,x*z,P.mul_mem hx hz,s,?_⟩
    rw [inv_mul_cancel_left,b]
  · exact ⟨x,hx,a,x⁻¹*z,P.mul_mem (P.inv_mem hx) hz,t,by rw [mul_inv_cancel_left,b]⟩
  · exact ⟨x,hx,a,goldenPair P x z hx hz (a.trans a5) b s⟩
  · exact ⟨x⁻¹,P.inv_mem hx,(invTr _).trans a,
      goldenPair P _ z (P.inv_mem hx) hz ((invTr _).trans (a.trans a5)) b t⟩

end Binary
end
