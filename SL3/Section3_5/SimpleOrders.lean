import SL3.Section3_4.NormalPowers
import SL3.Section3_5.Cole
import SL3.Section3_5.ElementaryTwo
import SL3.Section3_5.ValentinerSylow

/-! スカラーを含まない単純群で、射影群の位数候補 360 と 504 を除く。 -/
open Subgroup Equiv
noncomputable section

-- 10点上の位数18の置換には長さ9のサイクルが必要だが、残りの1点は固定される。
theorem sl3TenNoEighteen {X : Type} [Finite X] (c : Nat.card X = 10)
    (g : Perm X) (o : orderOf g = 18) : False := by
  classical
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card] at c
  have nine : 9 ∈ g.cycleType := by
    by_contra h
    have d : orderOf g ∣ 6 := by
      rw [← g.lcm_cycleType,Multiset.lcm_dvd]
      intro k hk
      have u := Perm.dvd_of_mem_cycleType hk
      rw [o] at u
      have v := (Multiset.le_sum_of_mem hk).trans g.sum_cycleType_le
      have ne : k ≠ 9 := fun e => h (e ▸ hk)
      have t : ∀ i : Fin 11, i.val ∣ 18 → i.val ≠ 9 → i.val ∣ 6 := by decide
      exact t ⟨k,by omega⟩ u ne
    rw [o] at d
    contradiction
  have s := Perm.cycleType_of_card_le_mem_cycleType_add_two (by omega) nine
  rw [← g.lcm_cycleType,s] at o
  revert o
  decide

-- 位数360の完全単純群に位数9の元があれば、正規化群の位数は36で、
-- 自己同型群の位数が6なので中心化群に対合が生じる。積は10点上で位数18を持てない。
theorem sl3Simple360NoNine {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    [Group.IsPerfect Γ] (c : Nat.card Γ = 360) {x : Γ} (o : orderOf x = 9) : False := by
  let H := zpowers x
  have h : Nat.card H = 9 := (Nat.card_zpowers x).trans o
  have nd : ¬ 3 ∣ H.index := by
    have a := H.card_mul_index
    rw [h,c] at a
    omega
  let P : Sylow 3 Γ := (IsPGroup.of_card (show Nat.card H = 3^2 from h)).toSylow nd
  let N := normalizer (H : Set Γ)
  let Z := centralizer (H : Set Γ)
  have i : N.index = 10 := sl3ValentinerIndex c P
  have n := N.index_mul_card
  rw [i,c] at n
  have div : Z.relIndex N ∣ 6 := by
    have d := Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective H.normalizerMonoidHom)
    rw [normalizerMonoidHom_ker,← index,← relIndex,IsCyclic.card_mulAut,h] at d
    exact d
  have u := Z.relIndex_mul_card N
  rw [inf_eq_left.mpr (show Z ≤ N from centralizer_le_normalizer _)] at u
  have e : 36 ∣ 6 * Nat.card Z := by
    have a := Nat.mul_dvd_mul_right div (Nat.card Z)
    rwa [u,show Nat.card N = 36 by omega] at a
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card Z by omega)
  have oy := (orderOf_injective Z.subtype Z.subtype_injective y).trans hy
  have comm : Commute x (Z.subtype y) := mem_centralizer_iff.mp y.property x (mem_zpowers _)
  have inj := sl3CosetInjective N (by intro t; rw [t,index_top] at i; contradiction)
  apply sl3TenNoEighteen (X := Γ ⧸ N) i (MulAction.toPermHom Γ (Γ ⧸ N) (x * Z.subtype y))
  rw [orderOf_injective _ inj,comm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [o,oy]; decide),o,oy]

-- スカラー部分群が自明なら位数360の場合には位数9の元が必要となり、矛盾する。
theorem sl3SimpleNot360 {G : Subgroup SL3C} [Finite G] [IsSimpleGroup G]
    [Group.IsPerfect G] (z : sl3Scalars G = ⊥) : Nat.card G ≠ 360 := by
  intro c
  obtain ⟨x,hx,o⟩ := sl3SquareThree z (by rw [c]; decide)
  exact sl3Simple360NoNine c ((orderOf_injective G.subtype G.subtype_injective ⟨x,hx⟩).symm.trans o)

-- 位数504の単純群には位数8の基本アーベル部分群が必要だが、SL(3,ℂ) には存在しない。
theorem sl3SimpleNot504 {G : Subgroup SL3C} [Finite G] [IsSimpleGroup G]
    [Group.IsPerfect G] : Nat.card G ≠ 504 := by
  intro c
  apply sl3Cole c
  intro K k exp
  have : Finite (K.map G.subtype) := Set.finite_coe_iff.mpr
    ((Set.toFinite (K : Set G)).image G.subtype)
  have b := sl3TwoRank (K.map G.subtype) (by
    rintro _ ⟨g,hg,rfl⟩
    rw [← map_pow,exp g hg,map_one])
  rw [card_map_of_injective G.subtype_injective,k] at b
  contradiction


-- 定理36の p = 3 の場合を仮定せず、シロー3部分群の作用と位数504の排除を組み合わせる。
theorem sl3SimpleBoundsOfInputs {G : Subgroup SL3C} [Finite G] [IsSimpleGroup G]
    [Group.IsPerfect G] (hp : sl3Primitive G) (b : SL3SimpleInputs G) : SL3SimpleBounds G :=
  sl3SimpleBoundsExcept504 sl3SimpleNot504 hp b

end
