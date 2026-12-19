import SL3.Section3_4.SimpleRestrictions

/-! 素数位数の元の中心化群が可換な場合のシロー部分群の作用。 -/
open Subgroup MulAction
noncomputable section
variable {G : Subgroup SL3C} [Finite G]

-- 非自明な有限 p 群から位数 p の元を選ぶ。
theorem sl3OrderPrimeIn {p : ℕ} [Fact p.Prime] {A : Type} [Group A] [Finite A] [Nontrivial A]
    (h : IsPGroup p A) : ∃ a : A, orderOf a = p :=
  exists_prime_orderOf_dvd_card' p (h.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')

-- 位数 p の各元の中心化群が可換であることを表す。
def sl3RegularPrime (G : Subgroup SL3C) (p : ℕ) : Prop :=
  ∀ {x a b : G}, orderOf x = p → Commute a x → Commute b x → Commute a b

variable {p : ℕ} [Fact p.Prime]

-- 非自明な p 部分群は中心に位数 p の元を持つので、その中心化群に含まれて可換である。
theorem sl3RegularAbelian (reg : sl3RegularPrime G p) (P : Subgroup G)
    (h : IsPGroup p P) : IsMulCommutative P := by
  rcases subsingleton_or_nontrivial P with s|s
  · exact IsMulCommutative.of_comm fun _ _ => Subsingleton.elim _ _
  have := h.center_nontrivial
  obtain ⟨x,o⟩ := sl3OrderPrimeIn (h.to_subgroup (center P))
  let f := P.subtype.comp (center P).subtype
  have e := (orderOf_injective f (P.subtype_injective.comp (center P).subtype_injective) x).trans o
  have c (a : P) : Commute a.val (f x) := congrArg P.subtype (mem_center_iff.mp x.property a)
  exact IsMulCommutative.of_comm fun a b => Subtype.ext (reg e (c a) (c b)).eq

-- 二つのシロー p 部分群が非単位元を共有すれば、共通の位数 p の元を中心化するので一致する。
theorem sl3RegularIntersection (reg : sl3RegularPrime G p) (P Q : Sylow p G)
    {x : G} (a : x ∈ P) (b : x ∈ Q) (ne : x ≠ 1) : P = Q := by
  let H := P.toSubgroup ⊓ Q.toSubgroup
  have : Nontrivial H := ⟨⟨⟨x,a,b⟩,1,fun e => ne (congrArg Subtype.val e)⟩⟩
  obtain ⟨y,o⟩ := sl3OrderPrimeIn (P.isPGroup.of_injective
    (inclusion (show H ≤ P.toSubgroup from inf_le_left)) (inclusion_injective _))
  have oy := (orderOf_injective H.subtype H.subtype_injective y).trans o
  have ab (R : Sylow p G) (m : y.val ∈ R) (g : G) (hg : g ∈ R) : Commute g y.val := by
    have := sl3RegularAbelian reg R.toSubgroup R.isPGroup
    exact congrArg Subtype.val (mul_comm' (⟨g,hg⟩ : R.toSubgroup) ⟨_,m⟩)
  have l : P.toSubgroup ≤ normalizer (Q : Set G) := by
    apply le_normalizer_iff.mpr
    intro g hg k hk
    rw [(reg oy (ab P y.property.1 g hg) (ab Q y.property.2 k hk)).eq,
      mul_inv_cancel_right]
    exact hk
  have f : Q ∈ fixedPoints P.toSubgroup (Sylow p G) :=
    fun t => Sylow.smul_eq_iff_mem_normalizer.mpr (l t.property)
  exact Sylow.ext (P.maximal_isPGroup.eq_of_le Q.isPGroup
    (P.isPGroup.sylow_mem_fixedPoints_iff.mp f))

-- 自由な有限群作用ではすべての軌道の大きさが群の位数に等しい。
theorem sl3FreeActionDvd {A X : Type} [Group A] [Finite A] [Finite X] [MulAction A X]
    (free : ∀ x : X, Function.Injective (fun a : A => a • x)) : Nat.card A ∣ Nat.card X := by
  classical
  let := Fintype.ofFinite (orbitRel.Quotient A X)
  rw [Nat.card_congr (selfEquivSigmaOrbits A X),Nat.card_sigma]
  apply Finset.dvd_sum
  intro i _
  have e (x : X) : Nat.card (orbit A x) = Nat.card A :=
    (Nat.card_coe_set_eq _).trans (Set.ncard_range_of_injective (free x))
  exact (e _).symm.dvd

-- 自分以外のシロー p 部分群に対する軌道写像は単射である。
theorem sl3RegularFree (reg : sl3RegularPrime G p) (P Q : Sylow p G) (ne : Q ≠ P) :
    Function.Injective (fun a : P.toSubgroup => a.val • Q) := by
  intro a b e
  have v : a.val • Q = b.val • Q := e
  have m : b.val⁻¹*a.val ∈ P.toSubgroup := P.toSubgroup.mul_mem (P.toSubgroup.inv_mem b.property) a.property
  have n : b.val⁻¹*a.val ∈ normalizer (Q : Set G) :=
    Sylow.smul_eq_iff_mem_normalizer.mp (by rw [mul_smul,v,inv_smul_smul])
  have t : b.val⁻¹*a.val ∈ P.toSubgroup ⊓ normalizer (Q : Set G) := ⟨m,n⟩
  rw [P.isPGroup.inf_normalizer_sylow Q] at t
  by_contra h
  exact ne (sl3RegularIntersection reg Q P t.2 m (fun u =>
    h (Subtype.ext (inv_mul_eq_one.mp u).symm)))

-- シロー p 部分群の個数は、その部分群の位数を法として1に合同である。
theorem sl3RegularCount (reg : sl3RegularPrime G p) (P : Sylow p G) :
    Nat.card P.toSubgroup ∣ Nat.card (Sylow p G) - 1 := by
  let X : SubMulAction P.toSubgroup (Sylow p G) := {
    carrier := {P}ᶜ
    smul_mem' := by
      intro a Q h e
      have u : a.val • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer a.property)
      exact h (smul_left_cancel a.val ((show a.val • Q = P from e).trans u.symm)) }
  have c : Nat.card X = Nat.card (Sylow p G) - 1 := by
    change Nat.card ↥(({P} : Set (Sylow p G))ᶜ) = _
    rw [Nat.card_coe_set_eq,Set.ncard_compl,Set.ncard_singleton]
  rw [← c]
  apply sl3FreeActionDvd
  intro Q a b e
  exact sl3RegularFree reg P Q.val Q.property (a₁:=a) (a₂:=b) (congrArg Subtype.val e : a.val • Q.val = b.val • Q.val)
-- 他のシロー部分群の個数が P の位数と一致すれば、その上の作用は正則である。
theorem sl3RegularTransitive (reg : sl3RegularPrime G p) (P : Sylow p G)
    (n : Nat.card (Sylow p G) = Nat.card P.toSubgroup + 1) (Q R : Sylow p G)
    (q : Q ≠ P) (r : R ≠ P) : ∃ x : P.toSubgroup, x.val • Q = R := by
  let g := fun x : P.toSubgroup => x.val • Q
  have eq : Set.range g = ({P} : Set (Sylow p G))ᶜ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨x,rfl⟩ e
      have b : x.val • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer x.property)
      exact q (smul_left_cancel x.val ((show x.val • Q = P from e).trans b.symm))
    · rw [Set.ncard_compl,Set.ncard_singleton,n,
        Set.ncard_range_of_injective (sl3RegularFree reg P Q q)]; omega
  exact (show R ∈ Set.range g by rw [eq]; exact r)

-- 正則軌道上で P の作用と可換な置換は1点の像で決まる。
theorem sl3RegularCentralBound [IsSimpleGroup G] (reg : sl3RegularPrime G p) (P : Sylow p G)
    (n : Nat.card (Sylow p G) = Nat.card P.toSubgroup + 1) :
    Nat.card (centralizer (P : Set G)) ≤ Nat.card P.toSubgroup := by
  let C := centralizer (P : Set G)
  let X := Sylow p G
  have many : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by change 1 < Nat.card (Sylow p G); rw [n]; have := Nat.card_pos (α:=P.toSubgroup); omega)
  obtain ⟨Q,q⟩ := exists_ne P
  have fixed (x : C) : x.val • P = P :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (centralizer_le_normalizer _ x.property)
  let f := MulAction.toPermHom G X
  have inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply (Subgroup.Normal.eq_bot_or_eq_top f.ker).resolve_right
    intro e
    have t : normalizer (P : Set G) = ⊤ := top_unique fun b _ => Sylow.smul_eq_iff_mem_normalizer.mp
      (DFunLike.congr_fun (MonoidHom.mem_ker.mp (show b ∈ f.ker by rw [e]; trivial)) P)
    rw [P.card_eq_index_normalizer,t,index_top] at n; have := Nat.card_pos (α:=P.toSubgroup); omega
  let g := fun x : C => x.val • Q
  have si : Function.Injective g := by
    intro a b e
    change a.val • Q = b.val • Q at e
    apply Subtype.ext
    apply inj
    apply Equiv.ext
    intro R
    change a.val • R = b.val • R
    by_cases r : R = P
    · rw [r,fixed,fixed]
    obtain ⟨x,rfl⟩ := sl3RegularTransitive reg P n Q R q r
    rw [← mul_smul,← mul_smul,← mem_centralizer_iff.mp a.property x.val x.property,
      ← mem_centralizer_iff.mp b.property x.val x.property,mul_smul,mul_smul,e]
  have sub : Set.range g ⊆ ({P} : Set X)ᶜ := by
    rintro _ ⟨a,rfl⟩ e
    exact q (smul_left_cancel a.val ((show a.val • Q = P from e).trans (fixed a).symm))
  have b := Set.ncard_le_ncard sub
  rw [Set.ncard_range_of_injective si,Set.ncard_compl,Set.ncard_singleton,n] at b
  simpa using b
end
