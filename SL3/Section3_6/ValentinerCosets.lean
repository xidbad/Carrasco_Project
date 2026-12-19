import SL3.Section3_5.Valentiner
import SL3.Section3_6.CentralNormalizers

/-! §3.6. (L) の中で H₁ を反転する元と Q と可換な元を剰余類から求める。 -/
open Subgroup
noncomputable section
-- 5 が素数であることを剰余類の計算に使えるようにする。
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Q による共役で H₁ の各冪がその逆元に移る。
theorem sl3Hpow_inv (i : ℕ) :
    sl3MinusSwap*sl3H1^i = (sl3H1^i)⁻¹*sl3MinusSwap := by
  have u : sl3H1⁻¹ = sl3H1^4 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ,sl3H5])
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,← mul_assoc,ih,mul_assoc,sl3Hflip,← u,← mul_assoc,
      ← mul_inv_rev,← pow_succ',pow_succ]

-- H₁ は自身の逆元とは異なる。
theorem sl3XQ_ne : sl3H1 ≠ sl3H1⁻¹ := by
  intro e
  have d := orderOf_dvd_of_pow_eq_one (show sl3H1^2 = 1 by
    rw [sq]; exact (congrArg (sl3H1 * ·) e).trans (mul_inv_cancel _))
  rw [orderOf_eq_prime sl3H5 sl3H1_ne] at d
  exact (by decide : ¬ 5 ∣ 2) d

-- 指定した交換関係を満たす K の外の対合 z による H₁ の共役像は K に入らない。
theorem sl3FiveOff {K : Subgroup SL3C} {z : SL3C} (hx : sl3H1 ∈ K)
    (out : z ∉ K) (zz : z^2 = 1)
    (swap : z*sl3H1^1*z = sl3H1^4*(z*sl3H1^4)) :
    MulAut.conj z sl3H1 ∉ K := by
  intro m
  rw [MulAut.conj_apply,inv_eq_of_mul_eq_one_right (show z*z = 1 by rw [← sq,zz]),
    ← pow_one sl3H1,swap] at m
  exact out ((K.mul_mem_cancel_right (K.pow_mem hx 4)).mp
    ((K.mul_mem_cancel_left (K.pow_mem hx 4)).mp m))

-- z による H₁ の共役像が K の外にあるとき、列挙した剰余類で H₁ を逆元に移す元は K に限られる。
theorem sl3InvertInCoset {K : Subgroup SL3C} {v z : SL3C} (hx : sl3H1 ∈ K)
    (off : MulAut.conj z sl3H1 ∉ K)
    (m : v ∈ K ∨ ∃ k ∈ K, ∃ i < 5, v = k*(z*sl3H1^i))
    (e : v*sl3H1 = sl3H1⁻¹*v) : v ∈ K := by
  rcases m with h|⟨k,hk,i,_,rfl⟩
  · exact h
  have a : k*(z*sl3H1) = sl3H1⁻¹*k*z := by
    apply mul_right_cancel (b := sl3H1^i)
    simp only [mul_assoc,(Commute.refl sl3H1).pow_left i |>.eq] at e ⊢
    exact e
  have b : MulAut.conj z sl3H1 = k⁻¹*(sl3H1⁻¹*k) := by
    apply mul_left_cancel (a := k)
    rw [MulAut.conj_apply,← mul_assoc,a,mul_inv_cancel_right,mul_inv_cancel_left]
  exact (off (b.symm ▸ K.mul_mem (K.inv_mem hk) (K.mul_mem (K.inv_mem hx) hk))).elim

-- 剰余類表示と Q との可換性から v を Q と可換な K の元 k か k z に絞る。
theorem sl3FixInCoset {K : Subgroup SL3C} {v z : SL3C} (hq : sl3MinusSwap ∈ K)
    (off : MulAut.conj z sl3H1 ∉ K) (comm : z*sl3MinusSwap = sl3MinusSwap*z)
    (m : v ∈ K ∨ ∃ k ∈ K, ∃ i < 5, v = k*(z*sl3H1^i))
    (e : v*sl3MinusSwap = sl3MinusSwap*v) :
    ∃ k ∈ K, k*sl3MinusSwap = sl3MinusSwap*k ∧ (v = k ∨ v = k*z) := by
  rcases m with h|⟨k,hk,i,hi,rfl⟩
  · exact ⟨v,h,e,.inl rfl⟩
  have u : k*(z*(sl3H1^i)^2)*sl3MinusSwap = sl3MinusSwap*k*z := by
    apply mul_right_cancel (b := sl3H1^i)
    rw [mul_assoc _ sl3MinusSwap,sl3Hpow_inv, mul_assoc k, mul_assoc z,sq,
      ← mul_assoc _ (sl3H1^i)⁻¹,mul_inv_cancel_right]
    simp only [mul_assoc] at e ⊢
    exact e
  have b : MulAut.conj z ((sl3H1^i)^2) = k⁻¹*(sl3MinusSwap*k*sl3MinusSwap⁻¹) := by
    apply mul_left_cancel (a := k)
    rw [mul_inv_cancel_left,MulAut.conj_apply,← mul_assoc]
    apply mul_right_cancel (b := z)
    rw [inv_mul_cancel_right,mul_assoc _ sl3MinusSwap⁻¹,
      show sl3MinusSwap⁻¹*z = z*sl3MinusSwap⁻¹ from
        (show Commute z sl3MinusSwap from comm).inv_right.eq.symm,← mul_assoc _ z sl3MinusSwap⁻¹,← u,
      mul_inv_cancel_right]
  have l : (sl3H1^i)^2 ∈ K.comap (MulAut.conj z).toMonoidHom := by
    change MulAut.conj z _ ∈ K
    rw [b]
    exact K.mul_mem (K.inv_mem hk) (K.mul_mem (K.mul_mem hq hk) (K.inv_mem hq))
  have h : i = 0 := by
    by_contra ne
    have nz : (sl3H1^i)^2 ≠ 1 := by
      rw [← pow_mul]
      intro d
      have t := orderOf_dvd_of_pow_eq_one d
      rw [orderOf_eq_prime sl3H5 sl3H1_ne] at t
      omega
    have r : ((sl3H1^i)^2)^5 = 1 := by
      rw [← pow_mul,← pow_mul,← mul_assoc i 2 5,mul_comm _ 5,pow_mul,sl3H5,one_pow]
    have card : Nat.card (zpowers sl3H1) = 5 := by
      rw [Nat.card_zpowers,orderOf_eq_prime sl3H5 sl3H1_ne]
    have := sl3FiniteCard card (by decide)
    have eq := Subgroup.eq_of_le_of_card_ge
      (zpowers_le.mpr ((zpowers sl3H1).pow_mem ((zpowers sl3H1).pow_mem (mem_zpowers _) i) 2))
      (by rw [card,Nat.card_zpowers,orderOf_eq_prime r nz])
    have w := zpowers_le.mpr l
    rw [eq] at w
    exact off (w (mem_zpowers sl3H1))
  rw [h,pow_zero,mul_one] at e ⊢
  exact ⟨k,hk,mul_right_cancel (b := z) (by rw [mul_assoc k,← comm,← mul_assoc,e,mul_assoc]),.inr rfl⟩

-- H₁ と Q の生成部分群で Q と可換な元は 1 と Q に限る。
theorem sl3PairQ (k : SL3C) (hk : k ∈ sl3HPair)
    (e : k*sl3MinusSwap = sl3MinusSwap*k) : k = 1 ∨ k = sl3MinusSwap := by
  obtain ⟨i,hi,u,hu,rfl⟩ := sl3HPair_step.2.2 _ hk
  obtain ⟨j,hj,rfl⟩ := sl3PowerRange sl3H5 sl3H1_ne hu
  rw [mul_assoc,((Commute.refl sl3MinusSwap).pow_left i).eq,← mul_assoc,
    ← mul_assoc,sl3Hpow_inv] at e
  have a := mul_right_cancel (mul_right_cancel e)
  have b : (sl3H1^j)^2 = 1 := by
    rw [sq]; exact (congrArg (sl3H1^j * ·) a).trans (mul_inv_cancel _)
  rw [← pow_mul] at b
  have d := orderOf_dvd_of_pow_eq_one b
  rw [orderOf_eq_prime sl3H5 sl3H1_ne] at d
  have h : j = 0 := by omega
  rw [h,pow_zero,one_mul]
  interval_cases i <;> simp

-- L で Q と可換な元を中心元、Q の冪、1・H₃・W・H₃W のいずれかの積で表す。
theorem sl3LFixQ {v : SL3C} (m : v ∈ sl3L)
    (e : v*sl3MinusSwap = sl3MinusSwap*v) :
    ∃ z ∈ sl3Center, ∃ q : SL3C, (q = 1 ∨ q = sl3MinusSwap) ∧
      (v = z*q ∨ v = z*(q*sl3H3) ∨ v = z*(q*sl3W) ∨ v = z*(q*(sl3H3*sl3W))) := by
  have h : sl3H ≤ sl3J := le_sup_left
  have x : sl3H1 ∈ sl3H := subset_closure (by simp)
  have y : sl3MinusSwap ∈ sl3H := subset_closure (by simp)
  obtain ⟨k,hk,ke,ve⟩ := sl3FixInCoset (h y)
    (sl3FiveOff (h x) sl3W_not_J sl3W2 sl3Wswap1) sl3WQ (sl3Lcosets.2 _ m) e
  have : sl3Center.Normal := by unfold sl3Center; infer_instance
  obtain ⟨u,hu,z,hz,rfl⟩ := mem_sup_of_normal_right.mp
    (show k ∈ sl3H ⊔ sl3Center from hk)
  rw [mul_assoc,← mem_center_iff.mp hz,← mul_assoc,← mul_assoc] at ke
  obtain ⟨q,hq,qe,ue⟩ := sl3FixInCoset (show sl3MinusSwap ∈ sl3HPair from subset_closure (by simp))
    (sl3FiveOff (subset_closure (by simp)) sl3Houtside sl3B2 sl3Hswap1) sl3BQ
    (sl3Hcosets.2 _ hu) (mul_right_cancel ke)
  refine ⟨z,hz,q,sl3PairQ q hq qe,?_⟩
  rw [mem_center_iff.mp hz u] at ve
  rcases ue with rfl|rfl <;> rcases ve with rfl|rfl <;> simp [mul_assoc]

-- L 内で H₁ を逆元に移し二乗が単位元となる行列は H₁ⁿ Q の形を持つ。
theorem sl3LInvert {v : SL3C} (m : v ∈ sl3L) (sqv : v^2 = 1)
    (e : v*sl3H1 = sl3H1⁻¹*v) : ∃ n : ℕ, v = sl3H1^n*sl3MinusSwap := by
  have x : sl3H1 ∈ sl3J := (show sl3H ≤ sl3J from le_sup_left) (subset_closure (by simp))
  have j := sl3InvertInCoset x (sl3FiveOff x sl3W_not_J sl3W2 sl3Wswap1) (sl3Lcosets.2 _ m) e
  have h := (sl3AdjoinCenter _ sl3Z_not_H).2.1 _ j
  rw [pow_succ _ 2,sqv,one_mul] at h
  have a : sl3H1 ∈ sl3HPair := subset_closure (by simp)
  have b := sl3InvertInCoset a (sl3FiveOff a sl3Houtside sl3B2 sl3Hswap1) (sl3Hcosets.2 _ h) e
  obtain ⟨i,hi,u,hu,rfl⟩ := sl3HPair_step.2.2 _ b
  obtain ⟨n,_,rfl⟩ := sl3PowerRange sl3H5 sl3H1_ne hu
  interval_cases i
  · rw [pow_zero,mul_one,((Commute.refl sl3H1).pow_left n).eq] at e
    exact (sl3XQ_ne (mul_right_cancel e)).elim
  · exact ⟨n,by rw [pow_one]⟩

end
