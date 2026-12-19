import Mathlib.GroupTheory.IndexNormal
import SL3.Section3_4.CubeBound

/-! §3.5 p.50. 定理42第1項の代わりに、位数81の部分群から直接、位数27の元か
3乗が非自明なスカラー行列になる元を取り出す。 -/
open Subgroup
noncomputable section

variable {G : Subgroup SL3C} [Finite G]

theorem sl3LargeCentralizer (c : Nat.card G = 81) (z : sl3Center ≤ G)
    (no : ¬ sl3ScalarCube G) :
    ∃ C : Subgroup G, C.index ≤ 3 ∧ IsMulCommutative C := by
  let Z := sl3Scalars G
  let q := QuotientGroup.mk' Z
  have cz : Nat.card Z = 3 := (Nat.card_congr (subgroupOfEquivOfLe z).toEquiv).trans sl3Center_card
  have cq : Nat.card (G ⧸ Z) = 3^3 := by
    have t := sl3CentralOrder G z
    change Nat.card G = 3 * Nat.card (G ⧸ Z) at t
    omega
  obtain ⟨k,hk,e⟩ := IsPGroup.card_center_eq_prime_pow cq (by decide)
  obtain ⟨v,o⟩ := exists_prime_orderOf_dvd_card' 3 (show 3 ∣ Nat.card (center (G ⧸ Z)) by
    rw [e]; exact dvd_pow_self 3 hk.ne')
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective Z v.val
  change q x = v.val at hx
  have oe : orderOf (q x) = 3 := hx.symm ▸ (orderOf_injective _ (center (G ⧸ Z)).subtype_injective v).trans o
  have ns : x.val ∉ sl3Center := by
    intro h
    have u : q x = 1 := (QuotientGroup.eq_one_iff x).mpr (show x ∈ Z from h)
    rw [u,orderOf_one] at oe
    contradiction
  have p : x.val^3 = 1 := by
    by_contra n
    have m : q (x^3) = 1 := by rw [map_pow]; exact orderOf_dvd_iff_pow_eq_one.mp oe.dvd
    exact no ⟨x.val,x.property,(QuotientGroup.eq_one_iff (x^3)).mp m,n⟩
  let C := centralizer ({x} : Set G)
  refine ⟨C,?_,?_⟩
  · rw [show C.index = (conjugatesOf x).ncard from index_centralizer_eq_ncard x]
    apply le_trans _ cz.le
    change _ ≤ Nat.card (Z : Set G)
    rw [Nat.card_coe_set_eq]
    apply Set.ncard_le_ncard_of_injOn (fun b => b*x⁻¹) _ (mul_left_injective _).injOn
    intro b hb
    obtain ⟨g,rfl⟩ := isConj_iff.mp hb
    change _ ∈ Z
    rw [← QuotientGroup.eq_one_iff]
    change q _ = 1
    have m := mem_center_iff.mp v.property (q g)
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,hx,m,mul_inv_cancel_right,mul_inv_cancel]
  · apply IsMulCommutative.of_comm
    intro a b
    have m (g : C) : Commute g.val.val x.val :=
      congrArg Subtype.val (mem_centralizer_singleton_iff.mp g.property).eq
    exact Subtype.ext (Subtype.ext (sl3ThreeCentralizer p ns (m a) (m b)).eq)

theorem sl3CubeSmall (c : Nat.card G = 81) (exp : ∀ x : G, x^9 = 1)
    (no : ¬ sl3ScalarCube G) (C : Subgroup G) [IsMulCommutative C] :
    Nat.card C ≤ 27 := by
  have d := (sl3CubeHom C).range.card_subgroup_dvd_card
  rw [c] at d
  have b := sl3CubeImage C exp no
  change _ ∣ 3^4 at d
  obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp d
  have u := sl3CubeSize C
  rw [e] at b u
  interval_cases i <;> first | contradiction | omega

theorem sl3EightyOne (c : Nat.card G = 81) (z : sl3Center ≤ G) :
    sl3HasOrder G 27 ∨ sl3ScalarCube G := by
  by_contra! h
  have exp (x : G) : x^9 = 1 := by
    have d := orderOf_dvd_natCard x
    rw [c] at d
    change orderOf x ∣ 3^4 at d
    obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp d
    have bad (y : G) (hy : orderOf y = 27) : False :=
      h.1 ⟨y.val,y.property,(orderOf_injective G.subtype G.subtype_injective y).trans hy⟩
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [e]
    interval_cases i
    · decide
    · decide
    · decide
    · exact (bad x e).elim
    exact (bad (x^3) (by rw [orderOf_pow,e]; decide)).elim
  obtain ⟨C,hi,ab⟩ := sl3LargeCentralizer c z h.2
  have b := sl3CubeSmall c exp h.2 C
  have i := C.index_mul_card
  rw [c] at i
  have ix : C.index = 3 := by interval_cases C.index <;> omega
  rw [ix] at i
  have : C.Normal := normal_of_index_eq_minFac_card (by
    rw [ix,c]
    have f := Nat.minFac_prime (show 81 ≠ 1 by decide)
    have d := f.dvd_of_dvd_pow (show (81 : ℕ).minFac ∣ 3^4 from Nat.minFac_dvd 81)
    exact ((Nat.prime_three.eq_one_or_self_of_dvd _ d).resolve_left f.ne_one).symm)
  have := sl3CubeNormal C
  have := (IsPGroup.of_card (show Nat.card G = 3^4 from c)).isNilpotent
  have nt : (sl3CubeHom C).range ≠ ⊥ := by
    intro t
    have s := sl3CubeSize C
    rw [t,card_bot] at s
    omega
  have nz := Group.IsNilpotent.inf_center_ne_bot_of_normal nt
  obtain ⟨⟨y,⟨⟨x,hx⟩,hy⟩⟩,n⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp nz
  have ne : y ≠ 1 := fun e => n (Subtype.ext e)
  change x.val^3 = y at hx
  have ns : y.val ∉ sl3Center := by
    intro m
    apply h.2
    refine ⟨x.val.val,x.val.property,?_,?_⟩
    · exact (show y.val = x.val.val^3 from congrArg Subtype.val hx.symm) ▸ m
    · intro t
      exact ne (hx.symm.trans (Subtype.ext t))
  have p : y.val^3 = 1 := congrArg G.subtype (show y^3 = 1 by rw [← hx,← pow_mul]; exact exp _)
  have : IsMulCommutative (⊤ : Subgroup G) := IsMulCommutative.of_comm fun a b =>
    Subtype.ext (Subtype.ext (sl3ThreeCentralizer p ns
      (show Commute a.val.val y.val from congrArg Subtype.val (mem_center_iff.mp hy a.val))
      (show Commute b.val.val y.val from congrArg Subtype.val (mem_center_iff.mp hy b.val))).eq)
  have bad := sl3CubeSmall c exp h.2 ⊤
  rw [card_top,c] at bad
  contradiction

end
