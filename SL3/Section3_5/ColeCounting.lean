import SL3.Section3_5.ColeCentralizers
import SL3.Section3_5.ElementaryTwo

/-! §3.5 p.50　位数504の単純群での Sylow 部分群と元の数え上げ。 -/
open Subgroup
noncomputable section
local instance sl3ColeCountSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]

-- 元 x を含む Sylow 3 部分群は C(x) の Sylow 3 部分群に制限できる。
-- その個数は C(x) の Sylow 2 部分群の位数を超えない。
omit [Group.IsPerfect Γ] in
theorem sl3ColeLabels (c : Nat.card Γ = 504) (x : Γ) (ne : x ≠ 1) (pow : x^9 = 1) :
    Nonempty ({P : Sylow 3 Γ // x ∈ P} ↪ {y : Γ // Commute y x ∧ y^8 = 1}) := by
  classical
  let C := centralizer ({x} : Set Γ)
  let A := {P : Sylow 3 Γ // x ∈ P}
  let f : A → Sylow 3 C := fun P => P.val.subtype (sl3ColeLe c P.val P.property)
  have fi : Function.Injective f := by
    intro P Q h
    apply Subtype.ext
    apply Sylow.ext
    have e := congrArg (fun R : Sylow 3 C => R.toSubgroup.map C.subtype) h
    change (P.val.toSubgroup.subgroupOf C).map C.subtype =
      (Q.val.toSubgroup.subgroupOf C).map C.subtype at e
    rwa [map_subgroupOf_eq_of_le (sl3ColeLe c P.val P.property),
      map_subgroupOf_eq_of_le (sl3ColeLe c Q.val Q.property)] at e
  let S : Sylow 2 C := Classical.arbitrary _
  have h : ¬ 7 ∣ Nat.card C := sl3ColeCoprime c (x:=x) (by
    intro d
    exact ne (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (by decide : Nat.Coprime 9 14) (orderOf_dvd_of_pow_eq_one pow) d)))
  have dv := C.card_subgroup_dvd_card
  rw [c] at dv
  have ds : Nat.card S.toSubgroup ∣ 8 := by
    have d := (S.toSubgroup.card_subgroup_dvd_card).trans dv
    obtain ⟨k,hk⟩ := S.isPGroup.exists_card_eq
    rw [hk] at d ⊢
    exact ((by decide : Nat.Coprime 2 63).pow_left k).dvd_of_dvd_mul_right (show 2^k ∣ 8*63 from d)
  let g : S.toSubgroup → {y : Γ // Commute y x ∧ y^8 = 1} := fun y =>
    ⟨y.val.val,mem_centralizer_singleton_iff.mp y.val.property,by
      have z := orderOf_dvd_iff_pow_eq_one.mp ((S.toSubgroup.orderOf_dvd_natCard y.property).trans ds)
      exact congrArg Subtype.val z⟩
  have gi : Function.Injective g := fun u v e => Subtype.ext (Subtype.ext (show (g u).val = (g v).val from congrArg Subtype.val e))
  let := Fintype.ofFinite A
  let := Fintype.ofFinite {y : Γ // Commute y x ∧ y^8 = 1}
  apply Function.Embedding.nonempty_of_card_le
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  by_cases hn : Nonempty A
  · obtain ⟨P⟩ := hn
    let R := f P
    have r : Nat.card R.toSubgroup = 9 :=
      (Nat.card_congr (subgroupOfEquivOfLe (sl3ColeLe c P.val P.property)).toEquiv).trans (sl3ColeThree c P.val)
    have eq := R.toSubgroup.card_mul_index
    rw [r] at eq
    have t : R.toSubgroup.index ∣ 8 := by
      have w : Nat.card C ∣ 72 :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h).symm.dvd_of_dvd_mul_right
          (show Nat.card C ∣ 72*7 from dv)
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9)
      rw [eq]; exact w
    have b : R.toSubgroup.index ≤ Nat.card S.toSubgroup := by
      obtain ⟨k,_,ek⟩ := (Nat.dvd_prime_pow Nat.prime_two (m:=3)).mp t
      rw [ek]
      exact Nat.le_of_dvd Nat.card_pos (S.pow_dvd_card_of_pow_dvd_card
        (show 2^k ∣ Nat.card C by rw [← eq,ek]; exact dvd_mul_left _ _))
    exact (Nat.card_le_card_of_injective f fi).trans
      ((Nat.le_of_dvd R.toSubgroup.index_pos R.card_dvd_index).trans (b.trans (Nat.card_le_card_of_injective g gi)))
  · have : IsEmpty A := not_nonempty_iff.mp hn
    rw [Nat.card_of_isEmpty]; exact Nat.zero_le _

-- 非単位元とそれを含む Sylow 部分群の組を数える。
abbrev SL3ColePairs (p : ℕ) (G : Type) [Group G] :=
  {a : G × Sylow p G // a.1 ∈ a.2 ∧ a.1 ≠ 1}

omit [IsSimpleGroup Γ] [Group.IsPerfect Γ] in
theorem sl3ColePairCard {p n : ℕ} (h : ∀ P : Sylow p Γ, Nat.card P.toSubgroup = n) :
    Nat.card (SL3ColePairs p Γ) = Nat.card (Sylow p Γ) * (n-1) := by
  classical
  let := Fintype.ofFinite (Sylow p Γ)
  let E : SL3ColePairs p Γ ≃ Σ P : Sylow p Γ, {x : P.toSubgroup // x ≠ 1} := {
    toFun := fun a => ⟨a.val.2,⟨⟨a.val.1,a.property.1⟩,fun e => a.property.2 (congrArg Subtype.val e)⟩⟩
    invFun := fun b => ⟨(b.2.val.val,b.1),b.2.val.property,fun e => b.2.property (Subtype.ext e)⟩
    left_inv := by rintro ⟨⟨x,P⟩,m⟩; rfl
    right_inv := by rintro ⟨P,⟨x,m⟩⟩; rfl }
  have cnt (P : Sylow p Γ) : Nat.card {x : P.toSubgroup // x ≠ 1} = n-1 := by
    let := Fintype.ofFinite P.toSubgroup
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x : P.toSubgroup => x = 1),
      ← Nat.card_eq_fintype_card,h]
    simp
  rw [Nat.card_congr E,Nat.card_sigma]
  simp only [cnt,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

omit [Group.IsPerfect Γ] in
theorem sl3ColeCount7 (c : Nat.card Γ = 504) :
    216 ≤ {x : Γ | orderOf x = 7}.ncard := by
  have h (a : SL3ColePairs 7 Γ) : orderOf a.val.1 = 7 := by
    have d := a.val.2.toSubgroup.orderOf_dvd_natCard a.property.1
    rw [sl3ColeSevenCard c] at d
    exact ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ d).resolve_left
      (fun e => a.property.2 (orderOf_eq_one_iff.mp e))
  have eq (a : SL3ColePairs 7 Γ) : zpowers a.val.1 = a.val.2.toSubgroup :=
    Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr a.property.1)
      (by rw [Nat.card_zpowers,h,sl3ColeSevenCard c])
  let f : SL3ColePairs 7 Γ → {x : Γ | orderOf x = 7} := fun a => ⟨a.val.1,h a⟩
  have inj : Function.Injective f := by
    intro a b e
    have t : a.val.1 = b.val.1 := congrArg Subtype.val e
    exact Subtype.ext (Prod.ext t (Sylow.ext (by rw [← eq a,← eq b,t])))
  have d := Nat.card_le_card_of_injective f inj
  rw [sl3ColePairCard (sl3ColeSevenCard c),sl3ColeN7 c,Nat.card_coe_set_eq] at d
  exact d

-- x の位数は9を、y の位数は8を割るので (xy)^64 = x。
theorem sl3ColeCount3 (c : Nat.card Γ = 504) :
    224 ≤ {a : Γ | (a^64)^9 = 1 ∧ a^64 ≠ 1}.ncard := by
  classical
  let A := SL3ColePairs 3 Γ
  have p (a : A) : a.val.1^9 = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [← sl3ColeThree c a.val.2]
    exact a.val.2.toSubgroup.orderOf_dvd_natCard a.property.1
  let L := fun x ne pow => Classical.choice (sl3ColeLabels c x ne pow)
  let y := fun a : A => L a.val.1 a.property.2 (p a) ⟨a.val.2,a.property.1⟩
  have recover (a : A) : (a.val.1*(y a).val)^64 = a.val.1 := by
    rw [(y a).property.1.symm.mul_pow,show 64=9*7+1 by decide,pow_succ,pow_mul,p a,one_pow,
      one_mul,show 9*7+1=8*8 by decide,pow_mul,(y a).property.2,one_pow,mul_one]
  let f : A → {a : Γ | (a^64)^9 = 1 ∧ a^64 ≠ 1} :=
    fun a => ⟨a.val.1*(y a).val,by rw [Set.mem_ofPred_eq,recover a]; exact ⟨p a,a.property.2⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨x,P⟩,m⟩ ⟨⟨z,Q⟩,n⟩ e
    have t := congrArg Subtype.val e
    have u := congrArg (fun w : Γ => w^64) t
    rw [recover,recover] at u
    change x = z at u
    subst z
    have v := mul_left_cancel t
    have w : P = Q := congrArg Subtype.val ((L x m.2 (p ⟨(x,P),m⟩)).injective
      (show L x m.2 (p ⟨(x,P),m⟩) ⟨P,m.1⟩ = L x m.2 (p ⟨(x,P),m⟩) ⟨Q,n.1⟩ from Subtype.ext v))
    subst Q; rfl
  have d := Nat.card_le_card_of_injective f inj
  unfold A at d
  rw [sl3ColePairCard (sl3ColeThree c),sl3ColeN3 c,Nat.card_coe_set_eq] at d
  exact d

end
