import SL3.Common.NormalReduction
import SL3.Section3_4.Simplicity
import SL3.Section3_5.Valentiner

/-! §§3.5.1–3. J, K, L のスカラー部分群による商を同定する。 -/
open Subgroup
noncomputable section

-- Z を含まない有限群 H を、中心を加えてからスカラー部分群で割った商群と同一視する。
def sl3CenterExtensionEquiv (H : Subgroup SL3C) [Finite H] (hz : sl3Z ∉ H) :
    H ≃* ((H ⊔ sl3Center : Subgroup SL3C) ⧸ sl3Scalars (H ⊔ sl3Center)) := by
  let G := H ⊔ sl3Center
  let q := QuotientGroup.mk' (sl3Scalars G)
  let f := q.comp (Subgroup.inclusion (show H ≤ G from le_sup_left))
  have step := sl3AdjoinCenter H hz
  have card : Nat.card H = Nat.card (G ⧸ sl3Scalars G) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      (step.1.symm.trans (sl3CentralOrder G le_sup_right))
  refine MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card _).mpr ⟨?_,card⟩)
  intro v
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (sl3Scalars G) v
  obtain ⟨i,_,k,hk,e⟩ := step.2.2 _ g.property
  refine ⟨⟨k,hk⟩,QuotientGroup.eq.mpr ?_⟩
  change k⁻¹*g.val ∈ sl3Center
  rw [e,inv_mul_cancel_left]
  exact sl3Center.pow_mem sl3Z_center i

-- J のスカラー部分群による商と交代群 A₅ の同型を定める。
def sl3JQuotient : (sl3J ⧸ sl3Scalars sl3J) ≃* alternatingGroup (Fin 5) := by
  have := sl3FiniteCard sl3H_card (by decide)
  exact (sl3CenterExtensionEquiv _ sl3Z_not_H).symm.trans sl3HEquivA5

-- K のスカラー部分群による商と I の7点上の置換表示との同型を定める。
def sl3KQuotient : (sl3K ⧸ sl3Scalars sl3K) ≃* sl3IPerm := by
  have := sl3FiniteCard sl3I_card (by decide)
  exact (sl3CenterExtensionEquiv _ sl3Z_not_I).symm.trans sl3IPermEquiv

-- J が L の部分群であることを示す。
theorem sl3J_le_L : sl3J ≤ sl3L := by
  rw [sl3J,sl3CenterGen]
  exact sup_le le_sup_left (zpowers_le.mpr sl3Z_mem_L)

-- J を L の内部の部分群として表す。
abbrev sl3Point := sl3J.subgroupOf sl3L
-- L の J による剰余類の集合を表す。
abbrev sl3Six := sl3L ⧸ sl3Point

-- L における J の剰余類は6個である。
theorem sl3Six_card : Nat.card sl3Six = 6 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup sl3Point
  have c : Nat.card sl3Point = 180 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe sl3J_le_L).toEquiv).trans sl3J_card
  rw [sl3L_card,c] at h
  change Nat.card (sl3L ⧸ sl3Point) = 6
  omega

/-- L の J に関する剰余類への作用の核。H が単純なので、核と H の交わりは
自明か H 全体。W による共役で後者を除外する。 -/
theorem sl3PointCore : sl3Point.normalCore = sl3Scalars sl3L := by
  have scalar : sl3Scalars sl3L ≤ sl3Point.normalCore := by
    intro x hx g
    change g.val*x.val*g.val⁻¹ ∈ sl3J
    rw [Subgroup.mem_center_iff.mp (show x.val ∈ sl3Center from hx) _,mul_inv_cancel_right]
    exact (show sl3Center ≤ sl3J from le_sup_right) hx
  refine le_antisymm ?_ scalar
  let f := Subgroup.inclusion (show sl3H ≤ sl3L from le_sup_left)
  have : IsSimpleGroup sl3H := sl3H_simple
  have : (sl3Point.normalCore.comap f).Normal :=
    (inferInstance : sl3Point.normalCore.Normal).comap f
  rcases Subgroup.Normal.eq_bot_or_eq_top (sl3Point.normalCore.comap f) with bot|top
  · intro x hx
    obtain ⟨i,_,k,hk,e⟩ := (sl3AdjoinCenter _ sl3Z_not_H).2.2 _
      (show x.val ∈ sl3J from sl3Point.normalCore_le hx)
    let z : sl3L := ⟨sl3Z^i,sl3L.pow_mem sl3Z_mem_L i⟩
    have hz : z ∈ sl3Point.normalCore := scalar (show z ∈ sl3Scalars sl3L from
      sl3Center.pow_mem sl3Z_center i)
    have eq : x = f ⟨k,hk⟩ * z := Subtype.ext e
    rw [eq] at hx
    have a : (⟨k,hk⟩ : sl3H) ∈ sl3Point.normalCore.comap f :=
      (sl3Point.normalCore.mul_mem_cancel_right hz).mp hx
    rw [bot,mem_bot] at a
    rw [eq,a,map_one,one_mul]
    exact sl3Center.pow_mem sl3Z_center i
  · have a : sl3H1 ∈ sl3H := subset_closure (by simp)
    have w : sl3W ∈ sl3L :=
      (show closure ({sl3W} : Set SL3C) ≤ sl3L from le_sup_right) (subset_closure (by simp))
    have b : f ⟨sl3H1,a⟩ ∈ sl3Point.normalCore := by
      change (⟨sl3H1,a⟩ : sl3H) ∈ sl3Point.normalCore.comap f
      rw [top]; exact mem_top _
    have c : sl3W*sl3H1*sl3W⁻¹ ∈ sl3J := b ⟨sl3W,w⟩
    rw [inv_eq_of_mul_eq_one_right (show sl3W*sl3W = 1 by rw [← sq,sl3W2]),
      ← pow_one sl3H1,sl3Wswap1] at c
    have d := sl3J.pow_mem ((show sl3H ≤ sl3J from le_sup_left) a) 4
    exact (sl3W_not_J ((sl3J.mul_mem_cancel_right d).mp
      ((sl3J.mul_mem_cancel_left d).mp c))).elim

-- 6個の剰余類への作用を用いて L のスカラー部分群による商と交代群 A₆ の同型を作る。
def sl3LQuotient : (sl3L ⧸ sl3Scalars sl3L) ≃* alternatingGroup (Fin 6) := by
  classical
  have : Finite sl3Six := (Nat.card_pos_iff.mp (sl3Six_card ▸ (by decide : 0 < 6))).2
  letI := Fintype.ofFinite sl3Six
  let f := MulAction.toPermHom sl3L sl3Six
  have ker : sl3Scalars sl3L = f.ker := sl3PointCore.symm.trans sl3Point.normalCore_eq_ker
  let e := (QuotientGroup.quotientMulEquivOfEq ker).trans (QuotientGroup.quotientKerEquivRange f)
  have card : Nat.card f.range = 360 := by
    have h := sl3CentralOrder sl3L (le_trans (show sl3Center ≤ sl3J from le_sup_right) sl3J_le_L)
    rw [sl3L_card,Nat.card_congr e.toEquiv] at h
    omega
  have idx := f.range.index_mul_card
  rw [Nat.card_perm,sl3Six_card,card] at idx
  norm_num [Nat.factorial] at idx
  have eq := Equiv.Perm.eq_alternatingGroup_of_index_eq_two
    (show f.range.index = 2 by omega)
  have c : Fintype.card sl3Six = 6 := by rw [← Nat.card_eq_fintype_card,sl3Six_card]
  exact e.trans ((MulEquiv.subgroupCongr eq).trans (Equiv.altCongrHom (Fintype.equivFinOfCardEq c)))

-- L をスカラー部分群で割ると単純群になる。
theorem sl3LQuotient_simple : IsSimpleGroup (sl3L ⧸ sl3Scalars sl3L) := by
  have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  exact sl3LQuotient.isSimpleGroup

-- J をスカラー部分群で割ると単純群になる。
theorem sl3JQuotient_simple : IsSimpleGroup (sl3J ⧸ sl3Scalars sl3J) := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  exact sl3JQuotient.isSimpleGroup

-- K をスカラー部分群で割ると単純群になる。
theorem sl3KQuotient_simple : IsSimpleGroup (sl3K ⧸ sl3Scalars sl3K) := by
  have := sl3IPerm_simple
  exact sl3KQuotient.isSimpleGroup

end
