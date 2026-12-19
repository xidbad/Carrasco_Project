import SL3.Section3_7.PrimitiveModels

/-! §§3.6–3.7. p.53 の第4項では、第3項に該当する場合を先に除外する。
第1–3項は外部の分類結果に依存しない。 -/
open Subgroup
noncomputable section

-- 単純群には指定した性質を持つ真の非自明正規部分群は存在しない。
theorem sl3SimpleNoNormal {G : Subgroup SL3C} [IsSimpleGroup G] (p : Subgroup SL3C → Prop) :
    ¬ sl3HasNormal G p := by
  rintro ⟨N,hn,b,t,_⟩
  exact t ((Subgroup.Normal.eq_bot_or_eq_top N).resolve_left b)

-- SL3PrimitiveCases を仮定すると有限単純原始群は H または I に共役である。
theorem sl3Section37_simple (cases : SL3PrimitiveCases) (G : Subgroup SL3C)
    [Finite G] [IsSimpleGroup G] (hp : sl3Primitive G) : sl3HI G := by
  have := sl3PrimitivePerfect hp (sl3SimpleNoNormal _) (sl3SimpleNoNormal _)
  exact sl3Section34 cases G hp

-- SL3PrimitiveCases を仮定する。有限原始群の真の非自明な正規部分群に可約なものがあり、非原始なものがなければ、全体は J、K、L のいずれかに共役である。
theorem sl3Section37_central (cases : SL3PrimitiveCases) (G : Subgroup SL3C) [Finite G]
    (hp : sl3Primitive G) (m : ¬ sl3HasNormal G sl3Imprimitive)
    (r : sl3HasNormal G sl3Reducible) : sl3JKL G := by
  by_cases n : sl3HasNormal G sl3Primitive
  · obtain ⟨N,hn,hb,ht,hp'⟩ := n
    have : Finite (N.map G.subtype) := Set.finite_coe_iff.mpr
      ((Set.toFinite (N : Set G)).image G.subtype)
    exact sl3Section36 hp m ⟨N,hn,hb,ht,sl3PrimitiveReduction cases (N.map G.subtype) hp'⟩
  obtain ⟨le,hs,_⟩ := sl3SimpleQuotient hp m n r
  have := sl3PrimitivePerfect hp m n
  obtain ⟨P,e⟩ := sl3Section35 cases G hp le
  exact ⟨P,.inr (.inr e)⟩

/-- §3.7 の5項。最後の2項だけが §§3.4–3.5 の未証明入力を使う。 -/
theorem sl3Section37 (G : Subgroup SL3C) [Finite G] :
    (sl3Reducible G → sl3AB G) ∧
    (sl3Imprimitive G → sl3CDTypes G) ∧
    (sl3Primitive G → sl3HasNormal G sl3Imprimitive → sl3EFG G) ∧
    (SL3PrimitiveCases → sl3Primitive G → ¬ sl3HasNormal G sl3Imprimitive →
      sl3HasNormal G sl3Reducible → sl3JKL G) ∧
    (SL3PrimitiveCases → sl3Primitive G → IsSimpleGroup G → sl3HI G) := by
  refine ⟨sl3Section37_reducible G,sl3ImprimitiveClassification G,sl3Section33,
    fun cases => sl3Section37_central cases G,?_⟩
  intro cases hp hs
  exact sl3Section37_simple cases G hp

/-- p.52 の (H) の議論では、中心を加えた (J) は実際に真の拡大である。 -/
theorem sl3Page52_J :
    Finite sl3J ∧ sl3Primitive sl3J ∧ sl3H < sl3J ∧ (sl3H.subgroupOf sl3J).Normal ∧
    Nat.card sl3J = 3 * Nat.card sl3H := by
  have lo : sl3H ≤ sl3J := le_sup_left
  have ne : sl3H ≠ sl3J := by
    intro e
    have c := sl3H_card
    rw [e,sl3J_card] at c
    contradiction
  have norm : sl3J ≤ normalizer (sl3H : Set SL3C) := by
    apply sup_le le_normalizer
    intro g hg
    rw [mem_normalizer_iff]
    intro x
    rw [← mem_center_iff.mp hg,mul_inv_cancel_right]
  exact ⟨sl3FiniteCard sl3J_card (by decide),sl3Primitive_mono lo sl3H_primitive,
    lt_of_le_of_ne lo ne,normal_subgroupOf_of_le_normalizer norm,(sl3AdjoinCenter _ sl3Z_not_H).1⟩

end
