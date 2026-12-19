import SL3.Section3_4.Characters
import SL3.Section3_4.TraceOrders
import SL3.Section3_4.A5Cycles

/-! §3.4.1 pp.48–49　位数60の原始単純群を (H) に共役で移す。 -/
open Subgroup
noncomputable section

theorem sl3AltTrInv (f : SL3Alt5 →* SL3C) {x a : SL3Alt5} (h : a*x*a⁻¹ = x⁻¹) :
    sl3Tr (f x)⁻¹ = sl3Tr (f x) := by
  rw [← map_inv,← h,map_mul,map_mul,map_inv,sl3TrConj]

theorem sl3AltTrPowers {x a : SL3Alt5} (h : a*x*a⁻¹ = x⁻¹)
    {f g : SL3Alt5 →* SL3C} (e : sl3Tr (f x) = sl3Tr (g x)) {n : ℕ} (hn : n < 5) :
    sl3Tr (f (x^n)) = sl3Tr (g (x^n)) := by
  have u := sl3AltTrInv f h
  have v := sl3AltTrInv g h
  rw [map_pow,map_pow]
  interval_cases n
  · simp
  · simpa using e
  · rw [sl3TrSquare,sl3TrSquare,u,v,e]
  · rw [sl3TrCube,sl3TrCube,u,v,e]
  · rw [show 4=2*2 by decide,pow_mul,pow_mul,sl3TrSquare,sl3TrSquare (g x ^ 2),
      ← _root_.inv_pow,← _root_.inv_pow,sl3TrSquare,sl3TrSquare,sl3TrSquare,sl3TrSquare,
      inv_inv,inv_inv,u,v,e]

-- 一つの5サイクルでトレースが合えば全ての元で一致する。
theorem sl3AltTrAll {f g : SL3Alt5 →* SL3C} (hf : Function.Injective f)
    (hg : Function.Injective g) (e : sl3Tr (f sl3AltFive) = sl3Tr (g sl3AltFive))
    (y : SL3Alt5) : sl3Tr (f y) = sl3Tr (g y) := by
  rcases sl3Alt5Orders y with rfl|o|o|o
  · simp
  · rw [sl3TrTwo ((orderOf_injective f hf y).trans o),sl3TrTwo ((orderOf_injective g hg y).trans o)]
  · obtain ⟨a,h⟩ := sl3AltThreeInv
    obtain ⟨b,n,hn,rfl⟩ := sl3Alt5Power (.inl rfl) sl3AltThreeOrder o
    rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,sl3TrConj,sl3TrConj]
    apply sl3AltTrPowers h _ (by omega)
    rw [sl3TrThree ((orderOf_injective f hf _).trans sl3AltThreeOrder) (sl3AltTrInv f h),
      sl3TrThree ((orderOf_injective g hg _).trans sl3AltThreeOrder) (sl3AltTrInv g h)]
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨b,n,hn,rfl⟩ := sl3Alt5Power (.inr rfl) sl3AltFiveOrder o
    rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,sl3TrConj,sl3TrConj]
    exact sl3AltTrPowers sl3AltFiveInv e hn

-- 5サイクルの二つの共役類を必要に応じて入れ換える。
theorem sl3AltTrMatch {f g : SL3Alt5 →* SL3C} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ a : MulAut SL3Alt5, ∀ y, sl3Tr (f y) = sl3Tr (g (a y)) := by
  have h := sl3TrFive ((orderOf_injective f hf _).trans sl3AltFiveOrder)
    (sl3AltTrInv f sl3AltFiveInv)
  have k := sl3TrFive ((orderOf_injective g hg _).trans sl3AltFiveOrder)
    (sl3AltTrInv g sl3AltFiveInv)
  by_cases eq : sl3Tr (f sl3AltFive) = sl3Tr (g sl3AltFive)
  · exact ⟨1,sl3AltTrAll hf hg eq⟩
  refine ⟨sl3AltTwist,sl3AltTrAll (g:=g.comp sl3AltTwist.toMonoidHom) hf
    (hg.comp sl3AltTwist.injective) ?_⟩
  change _ = sl3Tr (g (sl3AltTwist sl3AltFive))
  rw [sl3AltTwistFive,map_pow,sl3TrSquare,sl3AltTrInv g sl3AltFiveInv]
  have s := (mul_eq_zero.mp (show (sl3Tr (f sl3AltFive) - sl3Tr (g sl3AltFive)) *
      (sl3Tr (f sl3AltFive) + sl3Tr (g sl3AltFive) - 1) = 0 by
    linear_combination h - k)).resolve_left (sub_ne_zero.mpr eq)
  linear_combination s - k

theorem sl3Simple60 (G : Subgroup SL3C) [Finite G] [IsSimpleGroup G] [Group.IsPerfect G]
    (hp : sl3Primitive G) (c : Nat.card G = 60) :
    sl3UpToBasis G (fun K => K = sl3H) := by
  obtain ⟨e⟩ := sl3Order60A5 c
  let f := G.subtype.comp e.symm.toMonoidHom
  let g := sl3H.subtype.comp sl3HEquivA5.symm.toMonoidHom
  obtain ⟨a,t⟩ := sl3AltTrMatch (f:=f) (g:=g) (G.subtype_injective.comp e.symm.injective)
    (sl3H.subtype_injective.comp sl3HEquivA5.symm.injective)
  apply sl3MatchingTrace hp.1 ((e.trans a).trans sl3HEquivA5.symm)
  intro x
  have h := t (e x)
  change sl3Tr (e.symm (e x)).val = _ at h
  rw [e.symm_apply_apply] at h
  exact h

end
