import SL3.Section3_4.CubeBound
import SL3.Section3_4.RepeatedPair

/-! 定理38の補足。位数25の元がなければ Sylow 5 部分群の位数は25以下。
位数125の群で定理38の二元の議論を使うと、非可換な場合は位数6の元が生じる。 -/
open Subgroup
noncomputable section
local instance sl3RankFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem sl3No125 {G : Subgroup SL3C} [Finite G] (no : ¬ sl3HasOrder G 25) :
    ¬ 125 ∣ Nat.card G := by
  intro d
  obtain ⟨K,c,le⟩ := Sylow.exists_subgroup_card_pow_prime_le (by decide : Nat.Prime 5) G
    (show 5^3 ∣ Nat.card G from d)
  have := sl3FiniteCard c (by decide)
  have exp (x : SL3C) (h : x ∈ K) : x^5 = 1 := by
    have t := K.orderOf_dvd_natCard h
    rw [c] at t
    obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp t
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [e]
    interval_cases i
    · decide
    · decide
    · exact (no ⟨x,le h,e⟩).elim
    exact (no ⟨x^5,le (K.pow_mem h _),by rw [orderOf_pow' _ (by decide : 5 ≠ 0),e]; decide⟩).elim
  have six : ¬ sl3MixedSix K := by
    rintro ⟨w,hw,o,_⟩
    have t := orderOf_dvd_iff_pow_eq_one.mpr (exp w hw)
    rw [o] at t
    contradiction
  have red : sl3Reducible K := by
    by_contra irr
    have prim : sl3Primitive K := by
      refine ⟨irr,?_⟩
      intro lines
      obtain ⟨b,ρ,r⟩ := sl3LineAction K lines
      obtain ⟨g,hg⟩ := sl3HasCycle ρ (sl3NoFixedLine irr b ρ r)
      have p : ρ g ^ 5 = 1 := by rw [← map_pow,show g^5 = 1 from Subtype.ext (exp _ g.property),map_one]
      rw [hg] at p
      exact (by decide : sl3Tau^5 ≠ 1) p
    have rep := sl3SquareLarge (G:=K) (p:=5) (by rw [c]; decide)
      (by rintro ⟨x,hx,e⟩; exact no ⟨x,le hx,e⟩)
    exact sl3Theorem38 prim six 5 (by simp) rep
  have ab : IsMulCommutative K := by
    apply IsMulCommutative.of_comm
    intro x y
    apply Subtype.ext
    by_contra n
    exact six (sl3ReduciblePair red (p:=5) (.inl rfl) x.property y.property
      (exp _ x.property) (exp _ y.property) n).2.2
  have h := sl3DiagonalRank ab exp
  rw [c] at h
  contradiction

end
