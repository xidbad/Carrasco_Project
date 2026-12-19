import SL3.Section3_4.SylowFilter
import SL3.Section3_5.ColeSylow

/-! 16 個のシロー3部分群に対する位数9の元の作用。 -/
open Subgroup MulAction Equiv
noncomputable section

-- 16点上で9乗が恒等となる置換の3乗は、少なくとも7点を固定する。
theorem sl3SixteenFixed {X : Type} [Finite X] (n : Nat.card X = 16)
    (g : Perm X) (o : g^9 = 1) : 7 ≤ Nat.card (Function.fixedPoints (g^3 : Perm X)) := by
  classical
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card] at n
  rw [Nat.card_eq_fintype_card,Perm.card_fixedPoints,Perm.sum_cycleType,n]
  have size (x : X) (hx : x ∈ (g^3).support) : (g.cycleOf x).support.card = 9 := by
    rw [← (g.isCycle_cycleOf (Perm.mem_support.mp (g.support_pow_le 3 hx))).orderOf]
    have d := (g.orderOf_cycleOf_dvd_orderOf x).trans (orderOf_dvd_of_pow_eq_one o)
    have no : ¬ orderOf (g.cycleOf x) ∣ 3 := by
      intro k
      apply Perm.mem_support.mp hx
      rw [← g.cycleOf_pow_apply_self,orderOf_dvd_iff_pow_eq_one.mp k]; rfl
    have t := Nat.le_of_dvd (by decide : 0 < 9) d
    interval_cases i : orderOf (g.cycleOf x) <;> first | rfl | contradiction
  by_cases e : (g^3).support.Nonempty
  · obtain ⟨x,hx⟩ := e
    have sub : (g^3).support ⊆ (g.cycleOf x).support := by
      intro y hy
      apply Perm.mem_support_cycleOf_iff.mpr
      refine ⟨?_,g.support_pow_le 3 hx⟩
      by_contra ne
      have dis : Disjoint (g.cycleOf x).support (g.cycleOf y).support := by
        apply Finset.disjoint_left.mpr
        intro z hz hw
        exact ne ((Perm.mem_support_cycleOf_iff.mp hz).1.trans (Perm.mem_support_cycleOf_iff.mp hw).1.symm)
      have u := Finset.card_le_univ ((g.cycleOf x).support ∪ (g.cycleOf y).support)
      rw [Finset.card_union_of_disjoint dis,size x hx,size y hy,n] at u
      contradiction
    have := (Finset.card_le_card sub).trans_eq (size x hx)
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.card_empty]; decide

-- 位数288の完全単純群では位数9の元は存在しない。
theorem sl3Order288NoNine {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    [Group.IsPerfect Γ] (c : Nat.card Γ = 288) {x : Γ} (o : orderOf x = 9) : False := by
  classical
  let X := Sylow 3 Γ
  let P : Sylow 3 Γ := Classical.arbitrary _
  have test := sl3SylowFilter (show 3 ∣ Nat.card Γ by rw [c]; decide) P
  rw [c] at test
  have n : Nat.card X = 16 := by
    have t := test.2.2.2.1
    have table : ∀ i : Fin 96, sl3SylowTest 288 3 i.val → i.val = 16 := by decide
    exact table ⟨Nat.card (Sylow 3 Γ),by omega⟩ test
  let y := x^3
  have oy : orderOf y = 3 := by rw [orderOf_pow' _ (by decide : 3 ≠ 0),o]; decide
  let f := MulAction.toPermHom Γ X
  let A := Function.fixedPoints (f y)
  have low : 7 ≤ Nat.card A := by
    unfold A y
    rw [map_pow]
    exact sl3SixteenFixed n (f x) (by rw [← map_pow,← o,pow_orderOf_eq_one,map_one])
  let C := centralizer ({y} : Set Γ)
  have nt : C ≠ ⊤ := by
    intro h
    have z : y ∈ center Γ := mem_center_iff.mpr fun g =>
      (mem_centralizer_singleton_iff.mp (show g ∈ centralizer ({y} : Set Γ) by
        change g ∈ C; rw [h]; trivial)).eq
    have le : zpowers y ≤ center Γ := zpowers_le.mpr z
    have : (zpowers y).Normal := normal_of_le_center le
    have u := (Nat.card_zpowers y).trans oy
    rcases Subgroup.Normal.eq_bot_or_eq_top (zpowers y) with e|e
    · rw [e,card_bot] at u; contradiction
    · rw [e,card_top,c] at u; contradiction
  have card (Q : Sylow 3 Γ) : Nat.card Q.toSubgroup = 9 :=
    sl3ColeCard (k:=2) Q (by rw [c]; decide) (by rw [c]; decide)
  have sub (Q : A) : Q.val.toSubgroup ≤ C := by
    have m : y ∈ normalizer (Q.val : Set Γ) := Sylow.smul_eq_iff_mem_normalizer.mp Q.property
    have u := IsPGroup.of_card (show Nat.card (zpowers y) = 3^1 from (Nat.card_zpowers y).trans oy)
    have l : zpowers y ≤ Q.val.toSubgroup := u.sylow_mem_fixedPoints_iff.mp
      (fun a => Sylow.smul_eq_iff_mem_normalizer.mpr (zpowers_le.mpr m a.property))
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=3) (card Q.val)
    exact fun a ha => mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
      (mul_comm' (⟨a,ha⟩ : Q.val.toSubgroup) ⟨y,l (mem_zpowers _)⟩))
  let b : A → Sylow 3 C := fun Q => Q.val.subtype (sub Q)
  have inj : Function.Injective b := by
    intro Q R e
    apply Subtype.ext
    apply Sylow.ext
    have eq := congrArg (fun T : Sylow 3 C => T.toSubgroup.map C.subtype) e
    change (Q.val.toSubgroup.subgroupOf C).map C.subtype =
      (R.val.toSubgroup.subgroupOf C).map C.subtype at eq
    rwa [map_subgroupOf_eq_of_le (sub Q),map_subgroupOf_eq_of_le (sub R)] at eq
  obtain ⟨Q⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card A by omega)).1
  let T := b Q
  have tc : Nat.card T.toSubgroup = 9 :=
    (Nat.card_congr (subgroupOfEquivOfLe (sub Q)).toEquiv).trans (card Q.val)
  have h := (low.trans (Nat.card_le_card_of_injective b inj)).trans
    (Nat.le_of_dvd T.toSubgroup.index_pos T.card_dvd_index)
  have i := T.toSubgroup.card_mul_index
  rw [tc] at i
  have hi := C.index_mul_card
  rw [c] at hi
  have small : C.index ≤ 4 := by
    by_contra! bad
    have := Nat.mul_le_mul (show 5 ≤ C.index by omega) (show 63 ≤ Nat.card C by omega)
    omega
  have v := (sl3IndexBound C nt).trans (Nat.factorial_le small)
  rw [c] at v; contradiction
end
