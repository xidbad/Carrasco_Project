import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! §3.4 pp.47–48　位数が840を割る完全単純群の場合の系40・定理41の結論。 -/
open Subgroup MulAction
noncomputable section

-- p.47 系40 のうち p.48 で使う場合。位数35の元があれば、
-- その7乗が生成する Sylow 5 部分群の正規化群は指数6になる。
-- しかし単純群の忠実な6点作用に位数7の元は入らない。
theorem sl3NoOrder35 {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    (d : Nat.card Γ ∣ 840) (x : Γ) (o : orderOf x = 35) : False := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let H := zpowers (x^7)
  have c : Nat.card H = 5 := by
    rw [Nat.card_zpowers,orderOf_pow' _ (by decide : 7 ≠ 0),o]; decide
  have f : ¬ 5 ∣ H.index := by
    intro v
    have bad := dvd_trans (show 25 ∣ Nat.card Γ by
      rw [← H.card_mul_index,c]; exact Nat.mul_dvd_mul_left 5 v) d
    contradiction
  let P : Sylow 5 Γ := (IsPGroup.of_card (show Nat.card H = 5^1 from c)).toSylow f
  let N := normalizer (H : Set Γ)
  have nt : N ≠ ⊤ := by
    intro e
    have : H.Normal := normalizer_eq_top_iff.mp e
    rcases Subgroup.Normal.eq_bot_or_eq_top H with t|t
    · rw [t,card_bot] at c; contradiction
    · rw [t,card_top] at c
      have v := orderOf_dvd_natCard x
      rw [o,c] at v; contradiction
  have u : x ∈ N := by
    rw [show N = normalizer (H : Set Γ) from rfl,mem_normalizer_iff_map_conj_eq]
    unfold H
    rw [MonoidHom.map_zpowers,map_pow]
    change zpowers ((x*x*x⁻¹)^7) = _
    rw [mul_inv_cancel_right]
  have v : 35 ∣ Nat.card N := o ▸ N.orderOf_dvd_natCard u
  have w : N.index ∣ 24 := by
    apply Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 35)
    exact (Nat.mul_dvd_mul_left N.index v).trans (N.index_mul_card ▸ d : N.index * Nat.card N ∣ 840)
  have r : N.index % 5 = 1 := by
    have e := card_sylow_modEq_one 5 Γ
    rw [Sylow.card_eq_index_normalizer P] at e
    exact e
  have low := N.one_lt_index_of_ne_top nt
  have high := Nat.le_of_dvd (by decide : 0 < 24) w
  have six : N.index = 6 := by
    have : N.index = 6 ∨ N.index = 11 ∨ N.index = 16 ∨ N.index = 21 := by omega
    rcases this with e|e|e|e <;> rw [e] at w ⊢ <;> contradiction
  have inj : Function.Injective (MulAction.toPermHom Γ (Γ ⧸ N)) := by
    rw [← MonoidHom.ker_eq_bot_iff,← N.normalCore_eq_ker]
    exact (Subgroup.Normal.eq_bot_or_eq_top N.normalCore).resolve_right
      (fun e => nt (top_unique (e ▸ N.normalCore_le)))
  have a := (orderOf_dvd_natCard x).trans (Subgroup.card_dvd_of_injective _ inj)
  rw [o,Nat.card_perm,← index_eq_card,six] at a
  contradiction

variable {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]

-- 完全群の位数2の元は、どの有限置換表現でも偶置換となる。
omit [Finite Γ] [IsSimpleGroup Γ] in
theorem sl3EvenAction {X : Type} [Finite X] [MulAction Γ X] {y : Γ} (hy : orderOf y = 2) :
    (-1 : ℤˣ) ^ ((Nat.card X -
      Nat.card (Function.fixedPoints (MulAction.toPermHom Γ X y))) / 2) = 1 := by
  classical
  let := Fintype.ofFinite X
  let f := MulAction.toPermHom Γ X
  have e : f y ^ 2 = 1 := by rw [← map_pow,← hy,pow_orderOf_eq_one,map_one]
  have h : Equiv.Perm.sign (f y) = 1 := Group.Abelianization.commutator_le_ker
    (Equiv.Perm.sign.comp f) Group.IsPerfect.mem_commutator
  rw [Equiv.Perm.sign_of_pow_two_eq_one e] at h
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact h

-- Sylow 7 部分群が15個の場合、中心化群に位数2の元は存在しない。
theorem sl3Fifteen (P : Sylow 7 Γ) (n : Nat.card (Sylow 7 Γ) = 15)
    (y : Γ) (hy : y ∈ centralizer (P : Set Γ)) (o : orderOf y = 2) : False := by
  classical
  let X := Sylow 7 Γ
  let f := MulAction.toPermHom Γ X
  let S : SubMulAction P X := {
    carrier := Function.fixedPoints (f y)
    smul_mem' := by
      intro a b hb
      change y • (a.val • b) = a.val • b
      change y • b = b at hb
      rw [← mul_smul,← mem_centralizer_iff.mp hy _ a.property,mul_smul,hb] }
  have hP : P ∈ S := Sylow.smul_eq_iff_mem_normalizer.mpr (centralizer_le_normalizer _ hy)
  have unique : Nat.card (fixedPoints P S) = 1 := by
    have fixed : P ∈ fixedPoints P X := P.isPGroup.sylow_mem_fixedPoints_iff.mpr le_rfl
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨⟨P,hP⟩,fun a => Subtype.ext (fixed a)⟩,?_⟩
    rintro ⟨⟨Q,hQ⟩,u⟩
    have v : Q ∈ fixedPoints P X := fun a => congrArg Subtype.val (u a)
    have le := P.isPGroup.sylow_mem_fixedPoints_iff.mp v
    exact Subtype.ext (Subtype.ext (Sylow.ext (P.maximal_isPGroup.eq_of_le Q.isPGroup le).symm))
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have r := P.isPGroup.card_modEq_card_fixedPoints S
  rw [unique] at r
  have m : Nat.card S % 7 = 1 := r
  have lt : Nat.card S < 15 := by
    by_contra! ge
    have eq : (S : Set X) = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [Set.ncard_univ,← Nat.card_coe_set_eq]
      exact n ▸ ge
    have key : f.ker = ⊤ := by
      apply (Subgroup.Normal.eq_bot_or_eq_top f.ker).resolve_left
      intro e
      have k : y ∈ f.ker := by
        apply MonoidHom.mem_ker.mpr
        apply Equiv.ext; intro Q
        exact (show Q ∈ (S : Set X) by rw [eq]; trivial)
      rw [e,mem_bot] at k
      rw [k,orderOf_one] at o; contradiction
    have normal : (P : Subgroup Γ).Normal := by
      apply normalizer_eq_top_iff.mp
      apply top_unique
      intro g _
      have v : f g = 1 := MonoidHom.mem_ker.mp (show g ∈ f.ker by rw [key]; trivial)
      exact Sylow.smul_eq_iff_mem_normalizer.mp (DFunLike.congr_fun v P)
    have eqP (Q : Sylow 7 Γ) : Q = P :=
      Sylow.ext ((P.maximal_isPGroup.eq_of_le Q.isPGroup (P.isPGroup.le_sylow_of_normal Q)).symm)
    have bad := Nat.card_eq_one_iff_exists.mpr ⟨P,eqP⟩
    omega
  have sign : (-1 : ℤˣ)^((15 - Nat.card S)/2) = 1 := by
    rw [← n]; exact sl3EvenAction (X:=X) o
  rcases (show Nat.card S = 1 ∨ Nat.card S = 8 by omega) with h|h <;>
    rw [h] at sign <;> revert sign <;> decide

-- 7-Sylow の正規化群を中心化群で割った群は Aut(C₇) に埋め込める。
-- 5 が正規化群の位数を割れば位数35の元が生じる。残る場合は15点作用を使う。
theorem sl3NoDiv35 (d : Nat.card Γ ∣ 840) (div : 35 ∣ Nat.card Γ) : False := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have seven := dvd_trans (by decide : 7 ∣ 35) div
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 7 seven
  let H := zpowers x
  have c : Nat.card H = 7 := (Nat.card_zpowers x).trans hx
  have : IsCyclic H := isCyclic_of_prime_card c
  have f : ¬ 7 ∣ H.index := by
    intro v
    have bad := dvd_trans (show 49 ∣ Nat.card Γ by
      rw [← H.card_mul_index,c]; exact Nat.mul_dvd_mul_left 7 v) d
    contradiction
  let P : Sylow 7 Γ := (IsPGroup.of_card (show Nat.card H = 7^1 from c)).toSylow f
  let N := normalizer (H : Set Γ)
  let Z := centralizer (H : Set Γ)
  have le : Z ≤ N := centralizer_le_normalizer _
  have k : Z.relIndex N ∣ 6 := by
    have key := Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective H.normalizerMonoidHom)
    rw [normalizerMonoidHom_ker,← index,← relIndex,IsCyclic.card_mulAut,c] at key
    exact key
  have prod := Z.relIndex_mul_card N
  rw [inf_eq_left.mpr le] at prod
  have nz : ¬ 5 ∣ Nat.card Z := by
    intro v
    obtain ⟨y,o⟩ := exists_prime_orderOf_dvd_card' 5 v
    have oy := (orderOf_injective Z.subtype Z.subtype_injective y).trans o
    have comm : Commute x (Z.subtype y) := mem_centralizer_iff.mp y.property x (mem_zpowers _)
    exact sl3NoOrder35 d (x * Z.subtype y) (by
      rw [comm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx,oy]; decide),hx,oy])
  have nn : ¬ 5 ∣ Nat.card N := by
    rw [← prod]
    intro v
    exact ((by decide : Nat.Prime 5).dvd_mul.mp v).elim
      (fun a => (by decide : ¬ 5 ∣ 6) (a.trans k)) nz
  have m5 : 5 ∣ N.index := by
    have v := dvd_trans (by decide : 5 ∣ 35) div
    rw [← N.index_mul_card] at v
    exact ((by decide : Nat.Prime 5).dvd_mul.mp v).resolve_right nn
  have big : 7 < Nat.card N := by
    by_contra! v
    have he := Subgroup.eq_of_le_of_card_ge (show H ≤ N from le_normalizer) (v.trans_eq c.symm)
    have h : N ≤ Z := by
      rw [← he]
      intro a ha
      exact mem_centralizer_iff.mpr (fun b hb => congrArg Subtype.val
        (mul_comm' (⟨b,hb⟩ : H) ⟨a,ha⟩))
    have : IsCyclic (P : Subgroup Γ) := isCyclic_of_prime_card (show Nat.card (P : Subgroup Γ) = 7 from c)
    have bad := MonoidHom.not_dvd_card_ker_transferSylow P h
    have u : (MonoidHom.transferSylow P h).ker = ⊤ := top_unique
      (fun _ _ => Group.Abelianization.commutator_le_ker _ Group.IsPerfect.mem_commutator)
    rw [u,card_top] at bad
    exact bad seven
  have idx : N.index ∣ 120 := by
    have v : 7 ∣ Nat.card N := c ▸ Subgroup.card_dvd_of_le (show H ≤ N from le_normalizer)
    apply Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 7)
    exact (Nat.mul_dvd_mul_left N.index v).trans (N.index_mul_card ▸ d : N.index * Nat.card N ∣ 840)
  have small : N.index < 120 := by
    have t := (Nat.mul_lt_mul_of_pos_left big N.index_pos).trans_eq N.index_mul_card
    have := Nat.le_of_dvd (by decide : 0 < 840) d
    omega
  have r : N.index % 7 = 1 := by
    have e := card_sylow_modEq_one 7 Γ
    rw [Sylow.card_eq_index_normalizer P] at e
    exact e
  have fifteen : N.index = 15 := by
    have : N.index = 15 ∨ N.index = 50 ∨ N.index = 85 := by omega
    rcases this with e|e|e <;> rw [e] at idx ⊢ <;> contradiction
  have hn := N.index_mul_card
  rw [fifteen] at hn
  have four : 4 ∣ Nat.card N := by
    have dv : Nat.card N ∣ 56 := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 15)
      rw [hn]; exact d
    have v : 7 ∣ Nat.card N := c ▸ Subgroup.card_dvd_of_le (show H ≤ N from le_normalizer)
    have hi := Nat.le_of_dvd (by decide : 0 < 56) dv
    by_contra bad
    have val : Nat.card N = 14 := by
      have : Nat.card N = 14 ∨ Nat.card N = 21 ∨ Nat.card N = 35 ∨
          Nat.card N = 42 ∨ Nat.card N = 49 := by omega
      rcases this with e|e|e|e|e <;> rw [e] at dv ⊢ <;> contradiction
    rw [val] at hn
    obtain ⟨y,o⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card Γ by omega)
    have sign := sl3EvenAction (X:=Γ) o
    have em : IsEmpty (Function.fixedPoints (MulAction.toPermHom Γ Γ y)) := by
      constructor
      rintro ⟨a,ha⟩
      change y*a = a at ha
      rw [mul_right_cancel (ha.trans (one_mul a).symm),orderOf_one] at o
      contradiction
    rw [← hn,Nat.card_of_isEmpty] at sign
    revert sign; decide
  have even : 2 ∣ Nat.card Z := by
    have t : 4 ∣ 6 * Nat.card Z :=
      four.trans (prod ▸ Nat.mul_dvd_mul_right k (Nat.card Z) : Nat.card N ∣ 6 * Nat.card Z)
    omega
  obtain ⟨y,oy⟩ := exists_prime_orderOf_dvd_card' 2 even
  exact sl3Fifteen P ((Sylow.card_eq_index_normalizer P).trans fifteen) y.val y.property
    ((orderOf_injective Z.subtype Z.subtype_injective y).trans oy)

end
