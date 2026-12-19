import SL2.Section2_8.Centralizers

/-! # §2.8 Jordan の分類　極大可換部分群による分割と数え上げ -/

open MatrixGroups Matrix MulAction Quaternion

noncomputable section

/-! ## 3. 極大可換部分群による分割 -/

variable (G : Subgroup JordanSL)

/-- G のうち ±I₂ 以外の元。 -/
abbrev JordanElements := {x : G // jordanRegular x.val}

/-- すべての部分群に共通するスカラー元の個数。 -/
def jordanZ := Nat.card {x : G // ¬jordanRegular x.val}

/-- 非スカラー元の中心化群。同じ部分群は一度しか数えない。 -/
abbrev JordanParts :=
  {K : Subgroup G // ∃ g : G, jordanRegular g.val ∧ K = Subgroup.centralizer {g}}

-- 非スカラー元にその中心化群を対応させる。
def jordanPart (x : JordanElements G) : JordanParts G :=
  ⟨Subgroup.centralizer {x.val},x.val,x.property,rfl⟩

-- 非スカラー元は自身の中心化群に属する。
theorem jordan_self (x : JordanElements G) : x.val ∈ (jordanPart G x).val :=
  Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _)

-- 各中心化群に属する二元は可換である。
theorem jordan_abelian (K : JordanParts G) (x y : G) (hx : x ∈ K.val) (hy : y ∈ K.val) :
    Commute x y := by
  obtain ⟨g,hg,he⟩ := K.property
  rw [he] at hx hy
  exact Subtype.ext (jordan_step1 hg
    ((Subgroup.mem_centralizer_singleton_iff.mp hx).symm.map G.subtype)
    ((Subgroup.mem_centralizer_singleton_iff.mp hy).symm.map G.subtype)).eq

-- 非スカラー元の中心化群を含む可換部分群はその中心化群に一致する。
theorem jordan_maximal (K : JordanParts G) (L : Subgroup G) [IsMulCommutative L]
    (h : K.val ≤ L) : K.val = L := by
  obtain ⟨g,_,he⟩ := K.property
  have hg : g ∈ K.val := he.symm ▸ Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl g)
  refine le_antisymm h (fun y hy => ?_)
  rw [he]
  exact Subgroup.mem_centralizer_iff.mpr (by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact Subgroup.le_centralizer L hy g (h hg))

/-- 各非スカラー元はちょうど一つの極大可換部分群に属する。 -/
theorem jordan_unique (x : JordanElements G) (K : JordanParts G) :
    jordanPart G x = K ↔ x.val ∈ K.val := by
  constructor
  · rintro rfl; exact jordan_self G x
  intro hx
  obtain ⟨g,hg,he⟩ := K.property
  have ha : g ∈ K.val := by
    rw [he]
    exact Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _)
  have hb : g ∈ (jordanPart G x).val :=
    Subgroup.mem_centralizer_singleton_iff.mpr (jordan_abelian G K g x.val ha hx)
  apply Subtype.ext
  refine le_antisymm (fun y hy => ?_) (fun y hy => ?_)
  · rw [he]
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (jordan_abelian G (jordanPart G x) y g hy hb)
  · exact Subgroup.mem_centralizer_singleton_iff.mpr (jordan_abelian G K y x.val hy hx)

-- 群内のスカラー元はすべての非スカラー元の中心化群に属する。
theorem jordan_scalars (K : JordanParts G) (x : G) (hx : ¬jordanRegular x.val) :
    x ∈ K.val := by
  obtain ⟨g,_,he⟩ := K.property
  rw [he,Subgroup.mem_centralizer_singleton_iff]
  apply Subtype.ext
  change x.val*g.val = g.val*x.val
  by_cases h : x.val = 1
  · simp [h]
  · have h' : x.val = -1 := Classical.byContradiction fun hn => hx ⟨h,hn⟩
    simp [h']

-- 異なる二つの中心化群の共通部分は群内のスカラー元全体に等しい。
theorem jordan_intersection (K L : JordanParts G) (h : K ≠ L) (x : G) :
    x ∈ K.val ⊓ L.val ↔ ¬jordanRegular x.val := by
  constructor
  · rintro ⟨hk,hl⟩ hx
    exact h (((jordan_unique G ⟨x,hx⟩ K).mpr hk).symm.trans
      ((jordan_unique G ⟨x,hx⟩ L).mpr hl))
  · exact fun hx => ⟨jordan_scalars G K x hx,jordan_scalars G L x hx⟩

-- 有限集合の要素数を条件を満たす部分と満たさない部分に分けて数える。
theorem jordan_split {X : Type} [Finite X] (p : X → Prop) :
    Nat.card X = Nat.card {x // p x} + Nat.card {x // ¬p x} := by
  classical
  rw [← Nat.card_sum,Nat.card_congr (Equiv.sumCompl p)]

variable [Finite G]

-- 非スカラー元の中心化群全体が有限であることを示す。
instance jordanPartsFinite : Finite (JordanParts G) :=
  Finite.of_surjective (jordanPart G) (by
    rintro ⟨_,g,hg,rfl⟩
    exact ⟨⟨g,hg⟩,rfl⟩)

-- 指定した中心化群を持つ非スカラー元の個数を、中心化群の位数からスカラー元の個数を引いて求める。
theorem jordan_fiber (K : JordanParts G) :
    Nat.card {x : JordanElements G // jordanPart G x = K} = Nat.card K.val - jordanZ G := by
  let e : {x : JordanElements G // jordanPart G x = K} ≃
      {x : K.val // jordanRegular x.val.val} := {
    toFun x := ⟨⟨x.val.val,(jordan_unique G x.val K).mp x.property⟩,x.val.property⟩
    invFun x := ⟨⟨x.val.val,x.property⟩,(jordan_unique G _ K).mpr x.val.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let z : {x : K.val // ¬jordanRegular x.val.val} ≃ {x : G // ¬jordanRegular x.val} := {
    toFun x := ⟨x.val.val,x.property⟩
    invFun x := ⟨⟨x.val,jordan_scalars G K x.val x.property⟩,x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr e,jordan_split (fun x : K.val => jordanRegular x.val.val),
    Nat.card_congr z,jordanZ,Nat.add_sub_cancel]

/-- 原典の 1 を |Z| に置き換える。G がスカラーのみなら和は空。 -/
theorem jordan_step3 [Fintype (JordanParts G)] :
    Nat.card G = jordanZ G + ∑ K : JordanParts G, (Nat.card K.val - jordanZ G) := by
  rw [jordan_split (fun x : G => jordanRegular x.val),add_comm]
  congr 1
  change Nat.card (JordanElements G) = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (jordanPart G)),Nat.card_sigma]
  exact Finset.sum_congr rfl fun K _ => jordan_fiber G K

end
