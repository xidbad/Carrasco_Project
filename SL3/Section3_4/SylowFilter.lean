import SL3.Section3_4.SmallSimple

/-! 小位数の完全単純群についてのシローの定理と転送による判定。 -/
open Subgroup Equiv
noncomputable section

-- シロー部分群の個数 m と正規化群の位数 n/m に対する必要条件。
def sl3SylowTest (n p m : ℕ) : Prop :=
  4 < m ∧ m % p = 1 ∧ m*p ∣ n ∧ m*p < n ∧
  (m > 8 ∨ n ∣ m.factorial / 2) ∧
  (m ≠ 6 ∨ ¬ (n = 90 ∨ n = 120 ∨ n = 180)) ∧
  (if p^2 ∣ n then m*p^2 < n else ¬ Nat.Coprime (p-1) (n/(m*p)))

-- 有限範囲の候補を Lean のカーネルで検査する。
instance (n p m : ℕ) : Decidable (sl3SylowTest n p m) := by
  unfold sl3SylowTest
  infer_instance

variable {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]

-- 完全単純群の真部分群への剰余類作用は忠実で、像は交代群に入る。
theorem sl3AlternatingIndex (H : Subgroup Γ) (nt : H ≠ ⊤) :
    Nat.card Γ ∣ H.index.factorial / 2 := by
  classical
  let X := Γ ⧸ H
  let := Fintype.ofFinite X
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]; exact H.one_lt_index_of_ne_top nt)
  let f := MulAction.toPermHom Γ X
  let u := f.codRestrict (alternatingGroup X) (fun g => Perm.mem_alternatingGroup.mpr
    (Group.Abelianization.commutator_le_ker (Perm.sign.comp f) Group.IsPerfect.mem_commutator))
  have inj : Function.Injective u := fun _ _ e => sl3CosetInjective H nt (congrArg Subtype.val e)
  have d := Subgroup.card_dvd_of_injective _ inj
  rw [nat_card_alternatingGroup] at d
  exact d

-- 可換なシロー部分群は、完全群ではその正規化群の中心に含まれない。
omit [IsSimpleGroup Γ] in
theorem sl3NoncentralSylow {p : ℕ} [Fact p.Prime] (P : Sylow p Γ)
    (d : p ∣ Nat.card Γ) [IsMulCommutative P.toSubgroup] :
    ¬ normalizer (P : Set Γ) ≤ centralizer (P : Set Γ) := by
  intro h
  have ne := MonoidHom.not_dvd_card_ker_transferSylow P h
  have k : (MonoidHom.transferSylow P h).ker = ⊤ := top_unique
    (fun _ _ => Group.Abelianization.commutator_le_ker _ Group.IsPerfect.mem_commutator)
  rw [k,card_top] at ne
  exact ne d

-- 位数 p の場合は自己同型群の位数 p−1、位数 p² の場合は可換性を使う。
theorem sl3SylowFilter {p : ℕ} [Fact p.Prime] (d : p ∣ Nat.card Γ) (P : Sylow p Γ) :
    sl3SylowTest (Nat.card Γ) p (Nat.card (Sylow p Γ)) := by
  let H := P.toSubgroup
  let N := normalizer (H : Set Γ)
  have pr := Fact.out (p:=p.Prime)
  have nt : N ≠ ⊤ := by
    intro e
    have : H.Normal := normalizer_eq_top_iff.mp e
    have t := (Subgroup.Normal.eq_bot_or_eq_top H).resolve_left (P.ne_bot_of_dvd_card d)
    have u : IsPGroup p H := P.isPGroup
    rw [t] at u
    have := u.isNilpotent
    exact Group.IsPerfect.not_isSolvable Γ (Group.isSolvable_of_surjective
      (MonoidHom.range_eq_top.mp (Subgroup.range_subtype ⊤)))
  have a := sl3AlternatingIndex N nt
  have low : 4 < N.index := by
    by_contra! lo
    obtain ⟨m,dm,r,l,b,rest⟩ := sl3SylowCount (Γ:=Γ) d
    have u : Nat.card Γ ∣ 12 := by
      have h := N.one_lt_index_of_ne_top nt
      interval_cases e : N.index <;> exact a.trans (by decide)
    have small := Nat.le_of_dvd (by decide : 0 < 12) u
    have test : ∀ n : Fin 13, ∀ j k : Fin 13, n.val ∣ 12 → j.val.Prime →
        sl3CountTest n.val j.val k.val → False := by decide
    exact test ⟨Nat.card Γ,Nat.lt_succ_of_le small⟩ ⟨p,by have := Nat.le_of_dvd Nat.card_pos d; omega⟩
      ⟨m,by have := Nat.le_of_dvd Nat.card_pos dm; omega⟩ u pr ⟨dm,r,l,b,rest⟩
  have le : H ≤ N := le_normalizer
  have dv : p ∣ Nat.card H := P.dvd_card_of_dvd_card d
  have div : p ∣ Nat.card N := dv.trans (card_dvd_of_le le)
  have bound (k : ℕ) (dk : k ∣ Nat.card H) (ab : Nat.card H = k → IsMulCommutative H) :
      N.index*k < Nat.card Γ := by
    have lt : k < Nat.card N := by
      by_contra! bad
      have eq := Subgroup.eq_of_le_of_card_ge le (bad.trans (Nat.le_of_dvd Nat.card_pos dk))
      rw [← eq] at bad
      have : IsMulCommutative H := ab (le_antisymm bad (Nat.le_of_dvd Nat.card_pos dk))
      apply sl3NoncentralSylow P d
      change N ≤ _
      rw [← eq]
      exact fun x hx => mem_centralizer_iff.mpr fun y hy =>
        congrArg Subtype.val (mul_comm' (⟨y,hy⟩ : H) ⟨x,hx⟩)
    exact (Nat.mul_lt_mul_of_pos_left lt N.index_pos).trans_eq N.index_mul_card
  rw [P.card_eq_index_normalizer]
  refine ⟨low,?_,?_,bound p dv (fun e => by have := isCyclic_of_prime_card e; infer_instance),
    .inr a,or_iff_not_imp_left.mpr (fun e => sl3NotIndexSix N (not_ne_iff.mp e)),?_⟩
  · have r : Nat.card (Sylow p Γ) % p = 1 := Eq.trans (card_sylow_modEq_one p Γ) (Nat.mod_eq_of_lt pr.one_lt)
    rwa [P.card_eq_index_normalizer] at r
  · exact (Nat.mul_dvd_mul_left N.index div).trans N.index_mul_card.dvd
  split
  next h =>
    exact bound _ (P.pow_dvd_card_of_pow_dvd_card h)
      (fun e => IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=p) e)
  next h =>
    have cp : Nat.card H = p := by
      obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (show IsPGroup p H from P.isPGroup)
      rw [hk] at dv ⊢
      rcases k with _|_|k
      · simp [pr.not_dvd_one] at dv
      · simp
      · exact (h ((pow_dvd_pow p (by omega : 2 ≤ k+2)).trans
          (hk ▸ H.card_subgroup_dvd_card : p^(k+2) ∣ Nat.card Γ))).elim
    have : IsCyclic H := isCyclic_of_prime_card cp
    let Z := centralizer (H : Set Γ)
    have k : Z.relIndex N ∣ p-1 := by
      have key := Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective H.normalizerMonoidHom)
      rw [normalizerMonoidHom_ker,← index,← relIndex,IsCyclic.card_mulAut,cp,Nat.totient_prime pr] at key
      exact key
    have cent : H ≤ Z := fun x hx => mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (mul_comm' (⟨y,hy⟩ : H) ⟨x,hx⟩)
    have u := Z.relIndex_mul_card N
    rw [inf_eq_left.mpr (show Z ≤ N from centralizer_le_normalizer _)] at u
    have v : Z.relIndex N ∣ Nat.card Γ / (N.index*p) := by
      rw [Nat.dvd_div_iff_mul_dvd ((Nat.mul_dvd_mul_left N.index div).trans N.index_mul_card.dvd),
        mul_assoc,mul_comm p,← N.index_mul_card,← u]
      exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ (dv.trans (card_dvd_of_le cent)))
    intro co
    exact sl3NoncentralSylow P d (relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes co k v))
end
