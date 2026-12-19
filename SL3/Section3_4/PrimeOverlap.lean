import SL3.Section3_4.PrimeNormalizer

/-! 位数が異なる二つの素数で割り切れる元とシロー部分群の個数。 -/
open Subgroup MulAction
noncomputable section
variable {G : Subgroup SL3C} [Finite G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

-- シロー部分群内の位数 p の元を中心化すれば部分群全体を中心化する。
theorem sl3CentralOfRegular (r : sl3RegularPrime G p) (P : Sylow p G)
    {x g : G} (mx : x ∈ P) (ox : orderOf x = p) (h : Commute g x) :
    g ∈ centralizer (P : Set G) := by
  have := sl3RegularAbelian r P.toSubgroup P.isPGroup
  apply mem_centralizer_iff.mpr
  intro a ha
  have u : Commute a x := congrArg Subtype.val (mul_comm' (⟨a,ha⟩ : P) (⟨x,mx⟩ : P))
  exact (r ox u h).eq

-- シロー部分群を中心化する位数 p の元はその部分群に属する。
omit [Finite G] [Fact p.Prime] in
theorem sl3RegularInside (P : Sylow p G) {x : G} (o : orderOf x = p)
    (m : x ∈ centralizer (P : Set G)) : x ∈ P := by
  have a := IsPGroup.of_card (show Nat.card (zpowers x) = p^1 by rw [pow_one]; exact (Nat.card_zpowers _).trans o)
  have b := (zpowers_le.mpr m).trans (centralizer_le_normalizer _)
  have e : P ∈ fixedPoints (zpowers x) (Sylow p G) :=
    fun y => Sylow.smul_eq_iff_mem_normalizer.mpr (b y.property)
  exact a.sylow_mem_fixedPoints_iff.mp e (mem_zpowers _)

-- 中心化群が一致すれば正規化群の一方が他方に含まれる。
omit [Fact p.Prime] in
theorem sl3NormalizerInclusion (P : Sylow p G) (Q : Sylow q G)
    (eq : centralizer (P : Set G) = centralizer (Q : Set G))
    (r : sl3RegularPrime G q) {y : G} (my : y ∈ Q) (oy : orderOf y = q) :
    normalizer (P : Set G) ≤ normalizer (Q : Set G) := by
  intro g mg
  have cy : y ∈ centralizer (P : Set G) := by
    rw [eq]
    exact sl3CentralOfRegular r Q my oy (Commute.refl y)
  have c : MulAut.conj g y ∈ centralizer (Q : Set G) := by
    rw [← eq]
    apply mem_centralizer_iff.mpr
    intro a ha
    have u := (mem_normalizer_iff.mp ((normalizer (P : Set G)).inv_mem mg) a).mp ha
    rw [inv_inv] at u
    have t := congrArg (MulAut.conj g) (mem_centralizer_iff.mp cy _ u)
    rw [map_mul _ _ y,map_mul _ y _,show MulAut.conj g (g⁻¹*a*g) = a by simp [MulAut.conj_apply,mul_assoc]] at t
    exact t
  have og : orderOf (MulAut.conj g y) = q :=
    (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective y).trans oy
  have m := sl3RegularInside Q og c
  have n : MulAut.conj g y ∈ g • Q := by
    change MulAut.conj g y ∈ (g • Q).toSubgroup
    rw [Sylow.coe_subgroup_smul]
    exact ⟨y,my,rfl⟩
  exact Sylow.smul_eq_iff_mem_normalizer.mp (sl3RegularIntersection r _ _ n m
    (fun e => (Fact.out : q.Prime).ne_one (og.symm.trans (e ▸ orderOf_one))))

-- 位数が p と q の両方で割り切れる元があれば、対応するシロー部分群の個数は等しい。
theorem sl3CommonOrderCount (r : sl3RegularPrime G p) (s : sl3RegularPrime G q)
    (g : G) (a : p ∣ orderOf g) (b : q ∣ orderOf g) :
    Nat.card (Sylow p G) = Nat.card (Sylow q G) := by
  let x := g^(orderOf g / p)
  let y := g^(orderOf g / q)
  have ox : orderOf x = p := orderOf_pow_orderOf_div (orderOf_pos g).ne' a
  have oy : orderOf y = q := orderOf_pow_orderOf_div (orderOf_pos g).ne' b
  obtain ⟨P,l⟩ := (IsPGroup.of_card (show Nat.card (zpowers x) = p^1 by rw [pow_one]; exact (Nat.card_zpowers _).trans ox)).exists_le_sylow
  obtain ⟨Q,k⟩ := (IsPGroup.of_card (show Nat.card (zpowers y) = q^1 by rw [pow_one]; exact (Nat.card_zpowers _).trans oy)).exists_le_sylow
  have mx : x ∈ P := l (mem_zpowers _)
  have my : y ∈ Q := k (mem_zpowers _)
  have h : Commute x y := ((Commute.refl g).pow_left _).pow_right _
  have e : centralizer (P : Set G) = centralizer (Q : Set G) := by
    apply le_antisymm
    · intro z hz
      have u : Commute x z := mem_centralizer_iff.mp hz _ mx
      exact sl3CentralOfRegular s Q my oy (r ox u.symm h.symm)
    intro z hz
    have u : Commute y z := mem_centralizer_iff.mp hz _ my
    exact sl3CentralOfRegular r P mx ox (s oy u.symm h)
  rw [P.card_eq_index_normalizer,Q.card_eq_index_normalizer,
    le_antisymm (sl3NormalizerInclusion P Q e s my oy) (sl3NormalizerInclusion Q P e.symm r mx ox)]
end
