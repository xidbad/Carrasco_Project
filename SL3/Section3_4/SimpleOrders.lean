import SL3.Common.Pair
import SL3.Section3_3.HessianOrders
import SL3.Section3_4.SimpleRelations

/-! pp.48–49. H の位数10の部分群と I の位数21の部分群の剰余類。 -/
open Matrix Subgroup
noncomputable section
set_option maxHeartbeats 800000
-- 5 が素数であることを H の位数計算で使えるようにする。
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
-- 7 が素数であることを I の位数計算で使えるようにする。
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- H₁ と Q が生成する部分群を表す。
abbrev sl3HPair := sl3Pair sl3H1 sl3MinusSwap

-- 原始5乗根が 1 でないことを示す。
theorem sl3Hroot_ne : sl3Root 5 ≠ 1 :=
  (Complex.isPrimitiveRoot_exp 5 (by decide)).ne_one (by decide)

-- H₁ は単位行列ではない。
theorem sl3H1_ne : sl3H1 ≠ 1 := by
  intro e
  have h := congrArg (fun g : SL3C => g.val 2 2) e
  exact sl3Hroot_ne (by simpa [sl3H1] using h)

-- H₁ の巡回部分群に Q を加えると指数2の拡大になる。
theorem sl3HPair_step : sl3Step (zpowers sl3H1) sl3HPair sl3MinusSwap 2 := by
  apply sl3PairStep sl3H5 sl3H1_ne sl3RelQ2 sl3Hflip
  rw [sl3Hflip]
  intro e
  have u := mul_right_cancel e
  have ne := sl3H1_ne
  have m := sl3H5
  have a : sl3H1^3 = 1 := mul_right_cancel (show sl3H1^3*sl3H1 = 1*sl3H1 by rw [← pow_succ,u,one_mul])
  have d : 5 ∣ 3 := by simpa [orderOf_eq_prime m ne] using orderOf_dvd_iff_pow_eq_one.mpr a
  contradiction

-- H₁ と Q の生成部分群の位数は 10 である。
theorem sl3HPair_card : Nat.card sl3HPair = 10 := by
  rw [sl3HPair_step.1,Nat.card_zpowers,orderOf_eq_prime sl3H5 sl3H1_ne]

-- H₁ と Q の生成部分群の元を左から掛けると第1行は符号を除いて保たれる。
theorem sl3Hrow (k : SL3C) (hk : k ∈ sl3HPair) (g : SL3C) :
    ∃ a : ℂ, (a = 1 ∨ a = -1) ∧ ∀ i, (k*g).val 0 i = a*g.val 0 i := by
  obtain ⟨i,hi,u,hu,rfl⟩ := sl3HPair_step.2.2 _ hk
  obtain ⟨j,_,rfl⟩ := sl3PowerRange sl3H5 sl3H1_ne hu
  have row (n : ℕ) (v : SL3C) (l : Fin 3) :
      (sl3H1^n*v).val 0 l = v.val 0 l := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      rw [SpecialLinearGroup.coe_mul,Matrix.mul_apply]
      simp [sl3H1,Fin.sum_univ_succ] at ih ⊢; exact ih
  rw [mul_assoc]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact ⟨1,.inl rfl,fun l => by rw [row,pow_zero,one_mul,one_mul]⟩
  · exact ⟨-1,.inr rfl,fun l => by rw [row,pow_one,SpecialLinearGroup.coe_mul,Matrix.mul_apply]; simp [sl3MinusSwap,sl3Q,Fin.sum_univ_succ]⟩

-- H₃ は H₁ と Q の生成部分群に属さない。
theorem sl3Houtside : sl3H3 ∉ sl3HPair := by
  intro h
  obtain ⟨a,_,e⟩ := sl3Hrow _ h 1
  have bad := e 1
  rw [mul_one] at bad
  norm_num [sl3H3,sl3Golden] at bad

-- H₁ Q を Q H₁⁴ に書き換える。
theorem sl3Hreverse : sl3H1*sl3MinusSwap = sl3MinusSwap*sl3H1^4 := by
  have r (i : ℕ) : sl3MinusSwap*sl3H1^i = sl3H1^(4*i)*sl3MinusSwap := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,← mul_assoc,ih,mul_assoc,sl3Hflip,← mul_assoc,← pow_add,Nat.mul_succ]
  rw [r,show 4*4 = 5*3+1 by decide,pow_succ,pow_mul,sl3H5,one_pow,one_mul]

-- H を位数 10 の部分群の6個の剰余類に分解し全元の表示を得る。
theorem sl3Hcosets : Nat.card sl3H = Nat.card sl3HPair * (5+1) ∧
    ∀ g ∈ sl3H, g ∈ sl3HPair ∨ ∃ k ∈ sl3HPair, ∃ i < 5, g = k*(sl3H3*sl3H1^i) := by
  have := sl3FiniteCard sl3HPair_card (by decide)
  have x : sl3H1 ∈ sl3HPair := subset_closure (by simp)
  have y : sl3MinusSwap ∈ sl3HPair := subset_closure (by simp)
  refine sl3Cosets (K := sl3HPair) (G := sl3H) (p := 5) (X := {sl3H1,sl3MinusSwap}) (by decide) ?_ subset_closure ?_ x sl3Houtside sl3B2 ?_ ?_
  · unfold sl3H; congr 1; ext g; simp; tauto
  · apply Subgroup.closure_mono; intro g hg; simp at hg ⊢; tauto
  · simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
    exact ⟨sl3MoveCycle sl3H5,sl3MoveFlip sl3H5 y sl3Hreverse (b := 1) (by rw [pow_one,sl3BQ])⟩
  · intro i hi pos
    interval_cases i
    · exact ⟨_,sl3HPair.pow_mem x 4,4,by decide,sl3Hswap1⟩
    · exact ⟨_,sl3HPair.mul_mem (sl3HPair.pow_mem x 2) (sl3HPair.pow_mem y 1),2,by decide,sl3Hswap2⟩
    · exact ⟨_,sl3HPair.mul_mem (sl3HPair.pow_mem x 3) (sl3HPair.pow_mem y 1),3,by decide,sl3Hswap3⟩
    · exact ⟨_,sl3HPair.pow_mem x 1,1,by decide,sl3Hswap4⟩

-- H の位数は 60 である。
theorem sl3H_card : Nat.card sl3H = 60 := by rw [sl3Hcosets.1,sl3HPair_card]

-- I₁ と T が生成する部分群を表す。
abbrev sl3IPair := sl3Pair sl3I1 sl3T

-- 原始7乗根が 1 でないことを示す。
theorem sl3Iroot_ne : sl3Root 7 ≠ 1 :=
  (Complex.isPrimitiveRoot_exp 7 (by decide)).ne_one (by decide)

-- I₁ は単位行列ではない。
theorem sl3I1_ne : sl3I1 ≠ 1 := by
  intro e
  have h := congrArg (fun g : SL3C => g.val 0 0) e
  exact sl3Iroot_ne (by simpa [sl3I1] using h)

-- I₁ の巡回部分群に T を加えると指数3の拡大になる。
theorem sl3IPair_step : sl3Step (zpowers sl3I1) sl3IPair sl3T 3 := by
  apply sl3PairStep sl3I7 sl3I1_ne sl3RelT3 sl3Iflip
  rw [sl3Iflip]
  intro e
  have u := mul_right_cancel e
  have ne := sl3I1_ne
  have m := sl3I7
  apply ne; exact mul_right_cancel (show sl3I1*sl3I1 = 1*sl3I1 by rw [← sq,u,one_mul])

-- I₁ と T の生成部分群の位数は 21 である。
theorem sl3IPair_card : Nat.card sl3IPair = 21 := by
  rw [sl3IPair_step.1,Nat.card_zpowers,orderOf_eq_prime sl3I7 sl3I1_ne]

-- I₂ は I₁ と T の生成部分群に属さない。
theorem sl3Ioutside : sl3I2 ∉ sl3IPair := by
  intro h
  have f := sl3IPair_step.2.1 _ h
  have u : sl3I2^3 = sl3I2 := by rw [pow_succ,sl3C2,one_mul]
  rw [u] at f
  have d := orderOf_dvd_of_mem_zpowers f
  rw [orderOf_eq_prime sl3I7 sl3I1_ne] at d
  have one : sl3I2 = 1 := by
    have e := orderOf_dvd_iff_pow_eq_one.mp d
    rw [show 7 = 2*3+1 by decide,pow_succ,pow_mul,sl3C2,one_pow,one_mul] at e
    exact e
  have v := sl3CT
  rw [one,one_mul,mul_one,pow_two] at v
  have t : sl3T = 1 := mul_right_cancel (v.symm.trans (one_mul _).symm)
  exact sl3NotComm (by rw [t,one_mul,mul_one])

-- I₁ T を T I₁⁴ に書き換える。
theorem sl3Ireverse : sl3I1*sl3T = sl3T*sl3I1^4 := by
  have r (i : ℕ) : sl3T*sl3I1^i = sl3I1^(2*i)*sl3T := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,← mul_assoc,ih,mul_assoc,sl3Iflip,← mul_assoc,← pow_add,Nat.mul_succ]
  rw [r,show 2*4 = 7*1+1 by decide,pow_succ,pow_mul,sl3I7,one_pow,one_mul]

-- I を位数 21 の部分群の8個の剰余類に分解し全元の表示を得る。
theorem sl3Icosets : Nat.card sl3I = Nat.card sl3IPair * (7+1) ∧
    ∀ g ∈ sl3I, g ∈ sl3IPair ∨ ∃ k ∈ sl3IPair, ∃ i < 7, g = k*(sl3I2*sl3I1^i) := by
  have := sl3FiniteCard sl3IPair_card (by decide)
  have x : sl3I1 ∈ sl3IPair := subset_closure (by simp)
  have y : sl3T ∈ sl3IPair := subset_closure (by simp)
  refine sl3Cosets (K := sl3IPair) (G := sl3I) (p := 7) (X := {sl3I1,sl3T}) (by decide) ?_ subset_closure ?_ x sl3Ioutside sl3C2 ?_ ?_
  · unfold sl3I; congr 1; ext g; simp; tauto
  · apply Subgroup.closure_mono; intro g hg; simp at hg ⊢; tauto
  · simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
    exact ⟨sl3MoveCycle sl3I7,sl3MoveFlip sl3I7 y sl3Ireverse sl3CT⟩
  · intro i hi pos
    interval_cases i
    · exact ⟨_,sl3IPair.mul_mem (sl3IPair.pow_mem x 3) (sl3IPair.pow_mem y 2),3,by decide,sl3Iswap1⟩
    · exact ⟨_,sl3IPair.pow_mem x 5,5,by decide,sl3Iswap2⟩
    · exact ⟨_,sl3IPair.mul_mem (sl3IPair.pow_mem x 1) (sl3IPair.pow_mem y 1),1,by decide,sl3Iswap3⟩
    · exact ⟨_,sl3IPair.mul_mem (sl3IPair.pow_mem x 6) (sl3IPair.pow_mem y 1),6,by decide,sl3Iswap4⟩
    · exact ⟨_,sl3IPair.pow_mem x 2,2,by decide,sl3Iswap5⟩
    · exact ⟨_,sl3IPair.mul_mem (sl3IPair.pow_mem x 4) (sl3IPair.pow_mem y 2),4,by decide,sl3Iswap6⟩

-- I の位数は 168 である。
theorem sl3I_card : Nat.card sl3I = 168 := by rw [sl3Icosets.1,sl3IPair_card]

end
