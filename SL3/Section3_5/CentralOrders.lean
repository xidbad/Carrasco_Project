import SL3.Section3_4.SimpleOrders
import SL3.Section3_5.Central

/-! §3.5.1–2. 中心と H, I は自明な交わりを持つ。 -/
open Matrix Subgroup
noncomputable section

-- z と x の関係式から中心元 Z が K z xⁱ に属する可能性を排除する。
theorem sl3CentralInPair {K : Subgroup SL3C} {x z k v : SL3C} {i j : ℕ}
    (hx : x ∈ K) (hz : z ∉ K) (hk : k ∈ K) (hv : v ∈ K)
    (zz : z^2 = 1) (swap : z*x^1*z = v*(z*x^j)) (eq : sl3Z = k*(z*x^i)) : False := by
  have h : z*x*z⁻¹ ∈ K := by
    have e := mem_center_iff.mp sl3Z_center x
    rw [eq] at e
    have u : x*(k*z) = k*z*x := by
      apply mul_right_cancel (b := x^i)
      simpa only [mul_assoc, (Commute.refl x).pow_left i |>.eq] using e
    have a : z*x*z⁻¹ = k⁻¹*x*k := by
      apply mul_left_cancel (a := k)
      rw [← mul_assoc,← mul_assoc,← u, mul_assoc x, mul_inv_cancel_right,
        ← mul_assoc,mul_inv_cancel_left]
    rw [a]
    exact K.mul_mem (K.mul_mem (K.inv_mem hk) hx) hk
  rw [inv_eq_of_mul_eq_one_right (show z*z=1 by rw [←sq,zz]),← pow_one x,swap] at h
  exact hz ((K.mul_mem_cancel_right (K.pow_mem hx j)).mp ((K.mul_mem_cancel_left hv).mp h))

-- 中心の生成元 Z は H に属さない。
theorem sl3Z_not_H : sl3Z ∉ sl3H := by
  intro h
  rcases sl3Hcosets.2 _ h with m|⟨k,hk,i,_,e⟩
  · have d := card_dvd_of_le (zpowers_le.mpr m)
    rw [← sl3CenterGen,sl3Center_card,sl3HPair_card] at d
    contradiction
  have x : sl3H1 ∈ sl3HPair := subset_closure (by simp)
  exact sl3CentralInPair x sl3Houtside hk (sl3HPair.pow_mem x 4) sl3B2 sl3Hswap1 e

-- 中心の生成元 Z は I に属さない。
theorem sl3Z_not_I : sl3Z ∉ sl3I := by
  intro h
  have x : sl3I1 ∈ sl3IPair := subset_closure (by simp)
  have y : sl3T ∈ sl3IPair := subset_closure (by simp)
  rcases sl3Icosets.2 _ h with m|⟨k,hk,i,_,e⟩
  · obtain ⟨n,hn,a,ha,e⟩ := sl3IPair_step.2.2 _ m
    have hc : Commute a sl3I1 := by
      obtain ⟨j,rfl⟩ := ha
      exact (Commute.refl _).zpow_left _
    have ct : Commute sl3Z sl3I1 := (mem_center_iff.mp sl3Z_center _).symm
    rw [e] at ct
    have u : Commute (sl3T^n) sl3I1 := by
      apply mul_left_cancel (a := a)
      rw [← mul_assoc,ct.eq,← mul_assoc,← hc.eq,mul_assoc]
    have ne : ¬ Commute sl3T sl3I1 := by
      intro c
      have v := c.eq
      rw [sl3Iflip] at v
      have w := mul_right_cancel v
      exact sl3I1_ne (mul_right_cancel (show sl3I1*sl3I1 = 1*sl3I1 by rw [← sq,w,one_mul]))
    interval_cases n
    · rw [pow_zero,mul_one] at e
      rw [← e] at ha
      have d := orderOf_dvd_of_mem_zpowers ha
      have f : Fact (Nat.Prime 7) := ⟨by decide⟩
      rw [orderOf_eq_prime sl3I7 sl3I1_ne,orderOf_eq_prime sl3RelZ3 sl3Z_ne] at d
      contradiction
    · rw [pow_one] at u; exact ne u
    · have t := u.pow_left 2
      rw [← pow_mul,show 2*2 = 3+1 by decide,pow_succ,sl3RelT3,one_mul] at t
      exact ne t
  exact sl3CentralInPair x sl3Ioutside hk
    (sl3IPair.mul_mem (sl3IPair.pow_mem x 3) (sl3IPair.pow_mem y 2)) sl3C2 sl3Iswap1 e

-- Z を含まない部分群に中心を加えると指数3の拡大になる。
theorem sl3AdjoinCenter (K : Subgroup SL3C) (h : sl3Z ∉ K) :
    sl3Step K (K ⊔ sl3Center) sl3Z 3 := by
  apply sl3Extension
  · rw [sl3CenterGen]
  · rw [mem_normalizer_iff]
    intro g
    rw [← mem_center_iff.mp sl3Z_center g,mul_inv_cancel_right]
  · rw [sl3RelZ3]; exact one_mem _
  · exact h

-- J の位数は 180 である。
theorem sl3J_card : Nat.card sl3J = 180 := by
  rw [sl3J,(sl3AdjoinCenter _ sl3Z_not_H).1,sl3H_card]

-- K の位数は 504 である。
theorem sl3K_card : Nat.card sl3K = 504 := by
  rw [sl3K,(sl3AdjoinCenter _ sl3Z_not_I).1,sl3I_card]

end
