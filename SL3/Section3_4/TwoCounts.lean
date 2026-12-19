import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! シロー3部分群と7部分群の個数を同時に制限する整数論的補題。 -/

-- 二つのシロー部分群の個数の一方は、指数の係数の積の2倍以下となる。
theorem sl3CountsSmallGeneral {x y : ℕ} (pos : 0 < x*y) {a b u v : ℕ} (hu : 4 < u) (hv : 4 < v)
    (du : u ∣ x*b) (dv : v ∣ y*a) (ru : a ∣ u-1) (rv : b ∣ v-1) :
    u ≤ 2*(x*y) ∨ v ≤ 2*(x*y) := by
  have d : u*v ∣ (x*y)*(a*b) := by
    rw [show (x*y)*(a*b) = (x*b)*(y*a) by ring]
    exact Nat.mul_dvd_mul du dv
  have t : u*v ∣ (x*y)*((u-1)*(v-1)) := d.trans (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul ru rv))
  have e : (u-1)*(v-1)+(u+v-1) = u*v := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show v ≠ 0 by omega)
    rw [hi,hj,Nat.succ_sub_one,Nat.succ_sub_one,show i.succ+j.succ-1 = i+j+1 by omega]
    simp only [Nat.succ_eq_add_one]; ring
  have w : u*v ∣ (x*y)*(u+v-1) := by
    rw [Nat.dvd_add_iff_right t,← mul_add,e]
    exact dvd_mul_left _ _
  have l := Nat.le_of_dvd (show 0 < (x*y)*(u+v-1) from Nat.mul_pos pos (by omega)) w
  by_contra! h
  have r := Nat.mul_lt_mul_of_pos_right h.1 (show 0 < v by omega)
  have s := Nat.mul_lt_mul_of_pos_left h.2 (show 0 < u by omega)
  rw [mul_assoc] at r
  rw [mul_left_comm, mul_comm u (x*y)] at s
  rw [Nat.mul_sub, mul_one, mul_add] at l
  omega


-- u−1 が a の倍数、v−1 が b の倍数で uv が 20000ab を割るなら、
-- uv は 20000(u+v−1) も割る。従って u と v の一方は40000以下になる。
theorem sl3CountsSmall {a b u v : ℕ} (hu : 4 < u) (hv : 4 < v)
    (du : u ∣ 100*b) (dv : v ∣ 200*a) (ru : a ∣ u-1) (rv : b ∣ v-1) :
    u ≤ 40000 ∨ v ≤ 40000 :=
  sl3CountsSmallGeneral (x:=100) (y:=200) (by decide) hu hv du dv ru rv

-- p が素数なら M p^i の約数を M の約数と p の冪に分けられる。
theorem sl3SplitPower {p m n i : ℕ} (pr : p.Prime) (d : n ∣ m*p^i) :
    ∃ k ≤ i, ∃ t, t ∣ m ∧ n = t*p^k := by
  induction i generalizing n with
  | zero => exact ⟨0,le_rfl,n,by simpa using d,by simp⟩
  | succ i ih =>
    rw [pow_succ,← mul_assoc] at d
    by_cases h : p ∣ n
    · obtain ⟨r,rfl⟩ := h
      rw [mul_comm p] at d
      obtain ⟨k,hk,t,ht,e⟩ := ih (Nat.dvd_of_mul_dvd_mul_right pr.pos d)
      exact ⟨k+1,by omega,t,ht,by rw [mul_comm p,e,pow_succ,mul_assoc]⟩
    obtain ⟨k,hk,t,ht,e⟩ := ih ((pr.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right d)
    exact ⟨k,by omega,t,ht,e⟩

-- 7部分が49以上なら7部分は49または343である。
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sl3CountSevenExponent {i j u v : ℕ} (hu : 4 < u) (hv : 4 < v)
    (du : u ∣ 100*7^j) (dv : v ∣ 200*3^i) (ru : 3^i ∣ u-1) (rv : 7^j ∣ v-1) :
    j ≤ 3 := by
  have a := Nat.le_of_dvd (show 0 < u-1 by omega) ru
  have b := Nat.le_of_dvd (show 0 < v-1 by omega) rv
  have c := Nat.le_of_dvd (show 0 < 100*7^j by positivity) du
  have d := Nat.le_of_dvd (show 0 < 200*3^i by positivity) dv
  have bounds : 3^i ≤ 4000000 ∧ 7^j ≤ 8000000 := by
    rcases sl3CountsSmall hu hv du dv ru rv with h|h <;> omega
  have hi : i < 14 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h
    norm_num at this; omega
  obtain ⟨k,hk,t,ht,e⟩ := sl3SplitPower Nat.prime_three dv
  have tt := Nat.le_of_dvd (by decide : 0 < 200) ht
  have table : ∀ t : Fin 201, t.val ∣ 200 → ∀ k : Fin 14, 4 < t.val*3^k.val →
      ¬ 7^4 ∣ t.val*3^k.val-1 := by decide
  by_contra! h
  rw [e] at hv rv
  exact table ⟨t,by omega⟩ ht ⟨k,by omega⟩ hv ((pow_dvd_pow 7 h).trans rv)

-- 3部分と7部分の両方の合同条件から、7部分群の個数は50か540に限られる。
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem sl3CountSevenTable {i j u v : ℕ} (hj : 2 ≤ j) (hu : 4 < u) (hv : 4 < v)
    (du : u ∣ 100*7^j) (dv : v ∣ 200*3^i) (ru : 3^i ∣ u-1) (rv : 7^j ∣ v-1) :
    j = 2 ∧ (v = 50 ∨ (i = 3 ∧ u = 28 ∧ v = 540)) := by
  have small := sl3CountSevenExponent hu hv du dv ru rv
  have ii : i ≤ 3 := by
    by_contra! h
    have w := (pow_dvd_pow 3 h).trans ru
    obtain ⟨k,hk,t,ht,e⟩ := sl3SplitPower (by decide : Nat.Prime 7) du
    have tt := Nat.le_of_dvd (by decide : 0 < 100) ht
    have table : ∀ t : Fin 101, t.val ∣ 100 → ∀ k : Fin 4, 4 < t.val*7^k.val →
        ¬ 3^4 ∣ t.val*7^k.val-1 := by decide
    rw [e] at hu w
    exact table ⟨t,by omega⟩ ht ⟨k,by omega⟩ hu w
  obtain ⟨k,hk,t,ht,e⟩ := sl3SplitPower Nat.prime_three dv
  have tt := Nat.le_of_dvd (by decide : 0 < 200) ht
  have table : ∀ t : Fin 201, t.val ∣ 200 → ∀ k : Fin 4, 4 < t.val*3^k.val →
      49 ∣ t.val*3^k.val-1 → t.val*3^k.val = 50 ∨ (k.val = 3 ∧ t.val*3^k.val = 540) := by decide
  have w : 49 ∣ v-1 := (pow_dvd_pow 7 hj).trans rv
  have split : v = 50 ∨ (k = 3 ∧ v = 540) := by
    rw [e] at hv w ⊢
    exact table ⟨t,by omega⟩ ht ⟨k,by omega⟩ hv w
  have eq : j = 2 := by
    by_contra h
    rw [show j = 3 by omega] at rv
    rcases split with a|⟨_,a⟩ <;> rw [a] at rv <;> contradiction
  refine ⟨eq,split.imp_right (fun h => ⟨by omega,?_,h.2⟩)⟩
  rw [eq] at du
  rw [show i = 3 by omega] at ru
  obtain ⟨l,hl,s,hs,rfl⟩ := sl3SplitPower (by decide : Nat.Prime 7) du
  have b := Nat.le_of_dvd (by decide : 0 < 100) hs
  have test : ∀ s : Fin 101, s.val ∣ 100 → ∀ l : Fin 3, 4 < s.val*7^l.val →
      27 ∣ s.val*7^l.val-1 → s.val*7^l.val = 28 := by decide
  exact test ⟨s,by omega⟩ hs ⟨l,by omega⟩ hu ru
