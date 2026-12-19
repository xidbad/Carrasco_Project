import Mathlib.GroupTheory.Sylow
import SL3.Section3_4.Multipliers

/-! §3.4 p.48. Sylow 部分群と対角成分の重複から位数の上限を導く。 -/
open Matrix Subgroup
noncomputable section

-- G に位数 m の元が存在することを表す。
def sl3HasOrder (G : Subgroup SL3C) (m : ℕ) := ∃ x ∈ G, orderOf x = m

-- p² が群の位数を割り、位数 p² の元がなければ、全元の p 乗が単位元となる位数 p² の部分群を得る。
theorem sl3SquareAlternative {G : Subgroup SL3C} [Finite G] {p : ℕ} [Fact p.Prime]
    (d : p^2 ∣ Nat.card G) (no : ¬ sl3HasOrder G (p^2)) :
    ∃ K : Subgroup SL3C, K ≤ G ∧ Nat.card K = p^2 ∧ ∀ x ∈ K, x^p = 1 := by
  obtain ⟨K,card,le⟩ := Sylow.exists_subgroup_card_pow_prime_le (Fact.out : p.Prime) G d
  refine ⟨K,le,card,fun x hx => ?_⟩
  have k := K.orderOf_dvd_natCard hx
  rw [card,Nat.dvd_prime_pow (Fact.out : p.Prime)] at k
  obtain ⟨i,hi,h⟩ := k
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [h]
  interval_cases i
  · simp
  · simp
  · exact (no ⟨x,le hx,h⟩).elim

-- 非自明なスカラー元がなく位数が 9 の倍数なら位数 9 の元が存在する。
theorem sl3SquareThree {G : Subgroup SL3C} [Finite G] (z : sl3Scalars G = ⊥)
    (d : 9 ∣ Nat.card G) : sl3HasOrder G 9 := by
  by_contra no
  obtain ⟨K,le,h,e⟩ := sl3SquareAlternative (p := 3) d no
  obtain ⟨x,hx,ne,sc⟩ := sl3NineScalar h e
  have m : (⟨x,le hx⟩ : G) ∈ sl3Scalars G := sc
  rw [z,mem_bot] at m
  exact ne (congrArg Subtype.val m)

/-- 定理38に現れる「高々二つの異なる対角成分」の場合。 -/
def sl3TwoMultipliers (G : Subgroup SL3C) (p : ℕ) :=
  ∃ g ∈ G, orderOf g = p ∧ ∃ (P : SL3C) (a b : ℂ), (P*g*P⁻¹).val = diagonal ![a,a,b]

-- 位数が p² の倍数で位数 p² の元がなければ、重複固有値を持つ位数 p の元が存在する。
theorem sl3SquareLarge {G : Subgroup SL3C} [Finite G] {p : ℕ} [Fact p.Prime]
    (d : p^2 ∣ Nat.card G) (no : ¬ sl3HasOrder G (p^2)) : sl3TwoMultipliers G p := by
  obtain ⟨K,le,h,e⟩ := sl3SquareAlternative d no
  obtain ⟨g,hg,ne,r⟩ := sl3RepeatedMultiplier K h e
  exact ⟨g,le hg,orderOf_eq_prime (e _ hg) ne,r⟩

/-- pp.45–48 の外部文献に基づく制約。各フィールドはここでは証明していない。 -/
structure SL3SimpleBounds (G : Subgroup SL3C) : Prop where
  thm35 : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7
  cor37 : ∀ p ∈ ({3,5,7} : Set ℕ), ¬ sl3HasOrder G (p^2)
  thm38 : ∀ p ∈ ({5,7} : Set ℕ), ¬ sl3TwoMultipliers G p
  cor40 : ¬ sl3HasOrder G 35
  thm41 : 35 ∣ Nat.card G → sl3HasOrder G 35
  twoPart : ¬ 16 ∣ Nat.card G

-- スカラー部分群が自明で所定の位数制約を満たすとき群の位数は 120 または 168 を割る。
theorem sl3SimpleDivisors (G : Subgroup SL3C) [Finite G] (z : sl3Scalars G = ⊥)
    (b : SL3SimpleBounds G) : Nat.card G ∣ 120 ∨ Nat.card G ∣ 168 := by
  have pos : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have h3 : ¬ 3^2 ∣ Nat.card G := fun d => b.cor37 3 (by simp) (sl3SquareThree z d)
  have sq (p : ℕ) [Fact p.Prime] (m : p ∈ ({5,7} : Set ℕ)) : ¬ p^2 ∣ Nat.card G :=
    fun d => b.thm38 p m (sl3SquareLarge d (b.cor37 p (by simp at m ⊢; tauto)))
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have low (n : ℕ) (p : ℕ) (k : ℕ) (hp : p.Prime) (hn : n ≠ 0)
      (a : ¬ p^(k+1) ∣ Nat.card G) (v : p^k ∣ n) :
      (Nat.card G).factorization p ≤ n.factorization p :=
    (Nat.le_of_lt_succ (lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization pos).mpr a))).trans
      ((hp.pow_dvd_iff_le_factorization hn).mp v)
  have split : ¬ 7 ∣ Nat.card G ∨ ¬ 5 ∣ Nat.card G := by
    by_contra! h
    exact b.cor40 (b.thm41 (Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 5 7) h.2 h.1))
  rcases split with r|r
  · left
    apply (Nat.factorization_le_iff_dvd pos (by decide)).mp
    intro p
    by_cases h : p.Prime
    · by_cases d : p ∣ Nat.card G
      · have hp := b.thm35 p h d
        interval_cases p <;> first
          | exact (r d).elim
          | exact ((by decide : ¬ Nat.Prime _) h).elim
          | exact low _ 2 3 h (by decide) b.twoPart (by decide)
          | exact low _ 3 1 h (by decide) h3 (by decide)
          | exact low _ 5 1 h (by decide) (sq 5 (by simp)) (by decide)
      rw [Nat.factorization_eq_zero_of_not_dvd d]; exact Nat.zero_le _
    rw [Nat.factorization_eq_zero_of_not_prime _ h]; exact Nat.zero_le _
  · right
    apply (Nat.factorization_le_iff_dvd pos (by decide)).mp
    intro p
    by_cases h : p.Prime
    · by_cases d : p ∣ Nat.card G
      · have hp := b.thm35 p h d
        interval_cases p <;> first
          | exact (r d).elim
          | exact ((by decide : ¬ Nat.Prime _) h).elim
          | exact low _ 2 3 h (by decide) b.twoPart (by decide)
          | exact low _ 3 1 h (by decide) h3 (by decide)
          | exact low _ 7 1 h (by decide) (sq 7 (by simp)) (by decide)
      rw [Nat.factorization_eq_zero_of_not_dvd d]; exact Nat.zero_le _
    rw [Nat.factorization_eq_zero_of_not_prime _ h]; exact Nat.zero_le _

end
