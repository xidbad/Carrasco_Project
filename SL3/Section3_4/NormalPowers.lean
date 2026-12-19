import Mathlib.GroupTheory.IsPerfect
import SL3.Common.PerfectReduction
import SL3.Section3_4.FourthRoots
import SL3.Section3_4.FiveIndex
import SL3.Section3_4.LargePrimeBound
import SL3.Section3_4.NoTwentyFive
import SL3.Section3_4.SevenSylow

/-! pp.45–48. 定理35の概略の最後の段階と、定理36から系37への推論。
定理42で得られる位数4の例外も定理36の正規部分群を使って排除する。 -/
open Subgroup Matrix
noncomputable section

-- 元 x が G の正規 p 部分群に属することを表す。
def sl3NormalPower (G : Subgroup SL3C) (p : ℕ) (x : SL3C) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ IsPGroup p N ∧ x ∈ N.map G.subtype

-- 位数8の元と固有値 i が重複する元について、定理36で必要な結論。
structure SL3TwoInputs (G : Subgroup SL3C) : Prop where
  thm36Eight : ∀ g ∈ G, orderOf g = 8 → sl3NormalPower G 2 (g^4)
  thm36Four : ∀ g ∈ G, ∀ P : SL3C, (P*g*P⁻¹).val = diagonal ![Complex.I,Complex.I,-1] →
    sl3NormalPower G 2 (g^2)

-- 単純群について残る入力は位数8と重複固有値 i の二つの場合に限られる。
abbrev SL3SimpleInputs (G : Subgroup SL3C) := SL3TwoInputs G

-- 完全単純群の正規 p 部分群は自明である。
theorem sl3SimpleNormalP {G : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group.IsPerfect G] {p : ℕ} [Fact p.Prime] (N : Subgroup G) [N.Normal]
    (h : IsPGroup p N) : N = ⊥ := by
  apply (Subgroup.Normal.eq_bot_or_eq_top N).resolve_right
  intro e
  rw [e] at h
  have := h.isNilpotent
  exact Group.IsPerfect.not_isSolvable G (Group.isSolvable_of_surjective
    (MonoidHom.range_eq_top.mp (Subgroup.range_subtype ⊤)))

variable {G : Subgroup SL3C} [Finite G] [IsSimpleGroup G] [Group.IsPerfect G]

-- 完全単純群の正規 p 部分群に属する元は単位元である。
theorem sl3NormalPowerOne {p : ℕ} [Fact p.Prime] {x : SL3C}
    (h : sl3NormalPower G p x) : x = 1 := by
  obtain ⟨N,n,t,m⟩ := h
  rwa [sl3SimpleNormalP N t,Subgroup.map_bot,mem_bot] at m

-- 位数25の元の排除には定理36の奇素数の場合を必要としない。
theorem sl3Corollary37 (hp : sl3Primitive G) (z : sl3Scalars G = ⊥)
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card G) : ¬ sl3HasOrder G 25 := by
  rintro ⟨g,hg,o⟩
  exact sl3SimpleNo25 hp z bound two (o.symm.dvd.trans (G.orderOf_dvd_natCard hg))

-- 位数16の部分群を仮定して定理42の二つの場合をともに排除する。
omit [IsSimpleGroup G] [Group.IsPerfect G] in
theorem sl3TwoPartOfNormal (b : SL3TwoInputs G)
    (one : ∀ {x}, sl3NormalPower G 2 x → x = 1) : ¬ 16 ∣ Nat.card G := by
  intro d
  rcases sl3Theorem42Two d with ⟨g,hg,e⟩|⟨g,hg,P,e⟩
  · have t := orderOf_dvd_iff_pow_eq_one.mpr (one (b.thm36Eight g hg e))
    rw [e] at t
    contradiction
  have sq := one (b.thm36Four g hg P e)
  have k : (P*g*P⁻¹)^2 = 1 := by
    change (MulAut.conj P g)^2 = 1
    rw [← map_pow,sq,map_one]
  have t := congrArg (fun a : SL3C => a.val 0 0) k
  simp only [SpecialLinearGroup.coe_pow,e,diagonal_pow,diagonal_apply_eq,Pi.pow_apply,
    SpecialLinearGroup.coe_one,one_apply_eq] at t
  change Complex.I^2 = 1 at t
  rw [Complex.I_sq] at t
  norm_num at t

-- 2部分の制限から素因数の上界と単純群の位数条件を導く。
theorem sl3SimpleBoundsNumerical (not504 : Nat.card G ≠ 504) (hp : sl3Primitive G)
    (two : ¬ 16 ∣ Nat.card G) : SL3SimpleBounds G := by
  have z : sl3Scalars G = ⊥ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (sl3Scalars G) with e|e
    · exact e
    exact (sl3Primitive_nonscalar hp (Subgroup.subgroupOf_eq_top.mp e)).elim
  have bound (p : ℕ) (pr : p.Prime) (d : p ∣ Nat.card G) : p ≤ 7 := by
    have : Fact p.Prime := ⟨pr⟩
    exact sl3SimplePrimeBound hp z two d
  have five := sl3Corollary37 hp z bound two
  have seven := sl3NoOrder49 hp z bound two five
  have nine : ¬ 9 ∣ Nat.card G := fun d => not504 (sl3NineForces504 hp z bound two five seven d)
  refine ⟨bound,?_,?_,two⟩
  · intro p m
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
    rcases m with rfl|rfl|rfl
    · rintro ⟨g,hg,e⟩
      exact nine (e.symm.dvd.trans (G.orderOf_dvd_natCard hg))
    · exact five
    · exact seven
  exact sl3Theorem38Primitive hp

-- 位数504を除けば、位数9の元の排除も残る入力から従う。
theorem sl3SimpleBoundsExcept504 (not504 : Nat.card G ≠ 504) (hp : sl3Primitive G) (b : SL3SimpleInputs G) : SL3SimpleBounds G := by
  exact sl3SimpleBoundsNumerical not504 hp
    (sl3TwoPartOfNormal b (fun h => sl3NormalPowerOne h))

end
