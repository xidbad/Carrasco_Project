import SL3.Section3_5.ColeSylow

/-! §3.5 p.50　位数504の場合の中心化群と位数4の元。 -/
open Subgroup
noncomputable section
local instance sl3ColeCentralSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]

omit [Group.IsPerfect Γ] in
theorem sl3ColeC7 (c : Nat.card Γ = 504) {x y : Γ} (o : orderOf y = 7)
    (m : Commute x y) : orderOf x ∣ 14 := by
  have h := (Nat.card_zpowers y).trans o
  obtain ⟨P,hp⟩ := (IsPGroup.of_card (show Nat.card (zpowers y) = 7^1 by rw [pow_one,h])).exists_le_sylow
  have eq := Subgroup.eq_of_le_of_card_ge hp (by rw [sl3ColeSevenCard c P,h])
  have r := (normalizer (P : Set Γ)).index_mul_card
  rw [← P.card_eq_index_normalizer,sl3ColeN7 c,c] at r
  rw [← P.coe_coe,← eq] at r
  have a : x ∈ normalizer (zpowers y : Set Γ) :=
    centralizer_le_normalizer _ (mem_centralizer_iff.mpr (by rintro _ ⟨j,rfl⟩; exact (m.symm.zpow_left j).eq))
  exact ((normalizer (zpowers y : Set Γ)).orderOf_dvd_natCard a).trans
    (dvd_of_eq (by omega))

omit [Group.IsPerfect Γ] in
theorem sl3ColeCoprime (c : Nat.card Γ = 504) {x : Γ} (bad : ¬ orderOf x ∣ 14) :
    ¬ 7 ∣ Nat.card (centralizer ({x} : Set Γ)) := by
  let C := centralizer ({x} : Set Γ)
  intro d
  obtain ⟨y,o⟩ := exists_prime_orderOf_dvd_card' 7 d
  exact bad (sl3ColeC7 c ((orderOf_injective C.subtype C.subtype_injective y).trans o)
    (mem_centralizer_singleton_iff.mp y.property).symm)

omit [IsSimpleGroup Γ] [Group.IsPerfect Γ] in
theorem sl3ColeLe (c : Nat.card Γ = 504) {x : Γ} (P : Sylow 3 Γ) (m : x ∈ P) :
    P.toSubgroup ≤ centralizer ({x} : Set Γ) := by
  have : IsMulCommutative P.toSubgroup :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=3) (sl3ColeThree c P)
  exact fun y hy => mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (mul_comm' (⟨y,hy⟩ : P) ⟨x,m⟩))

-- 位数3の元を含む Sylow 3 部分群の位数は9。中心化群の指数は8以上。
theorem sl3ColeC3 (c : Nat.card Γ = 504) {x : Γ} (o : orderOf x = 3) :
    Nat.card (centralizer ({x} : Set Γ)) ∣ 36 := by
  let C := centralizer ({x} : Set Γ)
  have d := C.card_subgroup_dvd_card
  rw [c] at d
  have h := sl3ColeCoprime c (x:=x) (by rw [o]; decide)
  have a : C ≠ ⊤ := by intro t; apply h; change 7 ∣ Nat.card C; rw [t,card_top,c]; decide
  have i := sl3ColeIndex c C a
  have cp := C.index_mul_card
  have hi := Nat.mul_le_mul_right (Nat.card C) i
  rw [cp,c] at hi
  obtain ⟨P,hp⟩ := (IsPGroup.of_card (show Nat.card (zpowers x) = 3^1 by
    rw [Nat.card_zpowers,o,pow_one])).exists_le_sylow
  have n := Subgroup.card_dvd_of_le (sl3ColeLe c P (hp (mem_zpowers x)))
  rw [sl3ColeThree c P] at n
  change 9 ∣ Nat.card C at n
  change ¬ 7 ∣ Nat.card C at h
  have table : ∀ j : Fin 64, j.val ∣ 504 → 9 ∣ j.val → ¬ 7 ∣ j.val → j.val ∣ 36 := by decide
  exact table ⟨Nat.card C,by omega⟩ d n h

-- 位数36の中心化群に巡回 Sylow 2 部分群があれば、転送の核は正規な位数9の部分群となる。
theorem sl3ColeNot36 (c : Nat.card Γ = 504) (C : Subgroup Γ) (d : Nat.card C = 36)
    (a : C) (o : orderOf a = 4) : False := by
  have h := (Nat.card_zpowers a).trans o
  have no : ¬ 2 ∣ (zpowers a).index := by
    have q := (zpowers a).card_mul_index
    rw [h,d] at q; omega
  let S : Sylow 2 C := (IsPGroup.of_card (show Nat.card (zpowers a) = 2^2 from h)).toSylow no
  have cyc : IsCyclic S.toSubgroup := isCyclic_zpowers a
  have mf : (Nat.card C).minFac = 2 := by rw [d]; decide
  let K := (MonoidHom.transferSylow S (IsCyclic.normalizer_le_centralizer mf cyc)).ker
  have idx : K.index = 4 := (IsCyclic.isComplement' mf cyc).symm.index_eq_card.trans h
  have size : Nat.card K = 9 := by have q := K.index_mul_card; rw [idx,d] at q; omega
  let L := K.map C.subtype
  have lc : Nat.card L = 9 := (Subgroup.card_map_of_injective C.subtype_injective).trans size
  obtain ⟨P,hp⟩ := (IsPGroup.of_card (show Nat.card L = 3^2 from lc)).exists_le_sylow
  have eq := Subgroup.eq_of_le_of_card_ge hp (by rw [sl3ColeThree c P,lc])
  have le : C ≤ normalizer (P : Set Γ) := by
    rw [← P.coe_coe,← eq]
    apply le_normalizer_iff.mpr
    rintro x hx _ ⟨y,hy,rfl⟩
    exact ⟨_,Subgroup.Normal.conj_mem (H:=K) y hy (⟨x,hx⟩ : C),rfl⟩
  have n := (normalizer (P : Set Γ)).index_mul_card
  rw [← P.card_eq_index_normalizer,sl3ColeN3 c,c] at n
  have b := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le le)
  omega

theorem sl3ColeC4 (c : Nat.card Γ = 504) {x : Γ} (o : orderOf x = 4) :
    Nat.card (centralizer ({x} : Set Γ)) ≤ 8 := by
  let C := centralizer ({x} : Set Γ)
  have h : ¬ 7 ∣ Nat.card C := sl3ColeCoprime c (x:=x) (by rw [o]; decide)
  have no : ¬ 3 ∣ Nat.card C := by
    intro dv
    obtain ⟨y,oy⟩ := exists_prime_orderOf_dvd_card' 3 dv
    have t := (orderOf_injective C.subtype C.subtype_injective y).trans oy
    let Z := centralizer ({C.subtype y} : Set Γ)
    have hx : x ∈ Z := mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp y.property).symm
    have four := Z.orderOf_dvd_natCard hx
    rw [o] at four
    obtain ⟨P,hp⟩ := (IsPGroup.of_card (show Nat.card (zpowers (C.subtype y)) = 3^1 by
      rw [Nat.card_zpowers,t,pow_one])).exists_le_sylow
    have nine := Subgroup.card_dvd_of_le (sl3ColeLe c P (hp (mem_zpowers _)))
    rw [sl3ColeThree c P] at nine
    have eq : Nat.card Z = 36 := Nat.dvd_antisymm (sl3ColeC3 c t)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 9) four nine)
    exact sl3ColeNot36 c Z eq ⟨x,hx⟩ ((orderOf_injective Z.subtype Z.subtype_injective _).symm.trans o)
  have d := C.card_subgroup_dvd_card
  rw [c] at d
  have q : Nat.card C ∣ 8 := by
    have a : Nat.Coprime (Nat.card C) 7 := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h).symm
    have b : Nat.Coprime (Nat.card C) 3 := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr no).symm
    exact (a.mul_right (b.pow_right 2)).dvd_of_dvd_mul_right (show Nat.card C ∣ 8*(7*3^2) from d)
  exact Nat.le_of_dvd (by decide) q

end
