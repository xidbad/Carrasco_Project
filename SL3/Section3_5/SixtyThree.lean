import SL3.Section3_4.NineWeight
import SL3.Section3_5.SimpleQuotient

/-! 系40の位数63の場合を、スカラー商が単純な完全原始群について示す。 -/
open Subgroup
open scoped Classical
noncomputable section
variable {G : Subgroup SL3C} [Finite G]
local instance sl3Seven63 : Fact (Nat.Prime 7) := ⟨by decide⟩

-- シロー7部分群の個数が24を割るなら8になるが、8次交代群の位数は27で割れない。
theorem sl3SevenNot24 [Group.IsPerfect G] [IsSimpleGroup (G ⧸ sl3Scalars G)]
    (hp : sl3Primitive G) (z : sl3Center ≤ G) (a : 81 ∣ Nat.card G)
    (d : 7 ∣ Nat.card G) : ¬ Nat.card (Sylow 7 G) ∣ 24 := by
  intro b
  let P : Sylow 7 G := Classical.arbitrary _
  let N := normalizer (P : Set G)
  have nt : N ≠ ⊤ := fun h => sl3PrimeSylowNotNormal hp (by decide : 5 ≤ 7) d P
    (normalizer_eq_top_iff.mp h)
  have lo := one_lt_index_of_ne_top nt
  have t := sl3RegularCount (sl3RegularOfDistinct (by decide : 0 < 7)
    (sl3PrimeDistinct hp (by decide : Nat.Prime 7) (by decide))) P
  have m := (P.dvd_card_of_dvd_card d).trans t
  rw [P.card_eq_index_normalizer] at b m
  change N.index ∣ 24 at b
  change 7 ∣ N.index-1 at m
  have hi := Nat.le_of_dvd (by decide : 0 < 24) b
  have eight : N.index = 8 := by interval_cases N.index <;> first | rfl | contradiction
  let q := QuotientGroup.mk' (sl3Scalars G)
  have le : q.ker ≤ N := by
    unfold q
    rw [QuotientGroup.ker_mk']
    apply le_trans _ (centralizer_le_normalizer _)
    intro g hg
    exact mem_centralizer_iff.mpr fun y _ =>
      Subtype.ext (mem_center_iff.mp (show g.val ∈ sl3Center from hg) y.val)
  have e := (N.index_map_eq (QuotientGroup.mk'_surjective _) le).trans eight
  have f := sl3AlternatingIndex (N.map q) (by intro h; rw [h,index_top] at e; contradiction)
  rw [e] at f
  rw [sl3CentralOrder G z] at a
  have u : 27 ∣ Nat.card (G ⧸ sl3Scalars G) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) a
  exact (by decide : ¬ 27 ∣ Nat.factorial 8 / 2) (u.trans f)

-- 位数の3部分とシロー7部分群の個数の積を比較する。
theorem sl3SevenIndexBound (hp : sl3Primitive G) (two : ¬ 16 ∣ Nat.card G)
    (d : 7 ∣ Nat.card G) {i : ℕ} (hi : ¬ 3^(i+2) ∣ Nat.card G)
    (b : 3^i * Nat.card (Sylow 7 G) ∣ Nat.card G) : Nat.card (Sylow 7 G) ∣ 24 := by
  let v := Nat.card (Sylow 7 G)
  let P : Sylow 7 G := Classical.arbitrary _
  have lo : 1 < v := by
    unfold v
    rw [P.card_eq_index_normalizer]
    exact one_lt_index_of_ne_top (fun e => sl3PrimeSylowNotNormal hp (by decide) d P
      (normalizer_eq_top_iff.mp e))
  have u : (Nat.card G).factorization 3 ≤ i+1 := Nat.le_of_lt_succ
    (lt_of_not_ge (mt (Nat.prime_three.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr hi))
  have t := sl3SharedOrder hp (by decide : 5 ≤ 7) d two u
  have co : v.Coprime (v-1) := (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
  apply co.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 3^i by positivity)
  rw [← mul_assoc,show 3^i*24 = 8*3^(i+1) by ring]
  exact b.trans t

-- 3部分が243で位数27の元がない場合、位数63の元があれば二つの重みが両立しない。
theorem sl3No63Large [Group.IsPerfect G] [IsSimpleGroup (G ⧸ sl3Scalars G)]
    (hp : sl3Primitive G) (z : sl3Center ≤ G) (two : ¬ 16 ∣ Nat.card G)
    (no : ¬ sl3HasOrder G 27) (a : 243 ∣ Nat.card G) (d : 7 ∣ Nat.card G)
    (o : sl3HasOrder G 63) : False := by
  obtain ⟨x,ns,px,tr,dc⟩ := sl3CoreOf243 a no
  let C := centralizer ({x} : Set G)
  have : IsMulCommutative C := sl3CoreComm ns px
  have reg : sl3RegularPrime G 7 := sl3RegularOfDistinct (by decide : 0 < 7)
    (sl3PrimeDistinct hp (by decide : Nat.Prime 7) (by decide))
  have nd : ¬ 7 ∣ Nat.card C := by
    intro h
    obtain ⟨y,oy⟩ := exists_prime_orderOf_dvd_card' 7 h
    have u := (orderOf_injective C.subtype C.subtype_injective y).trans oy
    obtain ⟨P,l⟩ := (IsPGroup.of_card (show Nat.card (zpowers y.val) = 7^1 by
      rw [pow_one]; exact (Nat.card_zpowers _).trans u)).exists_le_sylow
    have sub : C ≤ normalizer (P : Set G) := by
      apply le_trans _ (centralizer_le_normalizer _)
      intro g hg
      exact sl3CentralOfRegular reg P (l (mem_zpowers _)) u
        (congrArg C.subtype (mul_comm' (⟨g,hg⟩ : C) y))
    apply sl3SevenNot24 hp z ((by decide : 81 ∣ 243).trans a) d
    apply sl3SevenIndexBound hp two d (i:=4) (fun b => no (sl3Order27Of729 b))
    rw [P.card_eq_index_normalizer]
    exact (Nat.mul_dvd_mul_right (dc.trans (card_dvd_of_le sub)) _).trans
      (normalizer (P : Set G)).card_mul_index.dvd
  obtain ⟨m,e⟩ := a
  have co : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr (fun b =>
    no (sl3Order27Of729 (by rw [e]; exact Nat.mul_dvd_mul_left 243 b)))
  let := Fintype.ofFinite G
  have lower := sl3ThreeDensity x ns px tr C rfl dc co (sl3CofactorExponent no e) nd
  have total := sl3TraceTotal hp.1
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y : G => 7 ∣ orderOf y)] at total
  have u : 4*sl3PrimeWeight G 7 ≤ 3*(Nat.card G : ℝ) := by
    unfold sl3PrimeWeight
    linarith only [total,lower]
  have b := sl3NineDensity hp (by decide : 5 ≤ 7) o d 3 (fun P => by
    have := sl3PrimeCyclic hp (by decide : 5 ≤ 7) P.toSubgroup P.isPGroup
    exact sl3PrimeActionBound P d)
  have pos : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  push_cast at b
  linarith only [pos,u,b]

-- 系40のうち、分類で必要な位数63の場合。
theorem sl3No63 [Group.IsPerfect G] [IsSimpleGroup (G ⧸ sl3Scalars G)]
    (hp : sl3Primitive G) (z : sl3Center ≤ G) (two : ¬ 16 ∣ Nat.card G)
    (no : ¬ sl3HasOrder G 27) (a : 81 ∣ Nat.card G) : ¬ sl3HasOrder G 63 := by
  intro o
  have d : 7 ∣ Nat.card G := by
    obtain ⟨x,hx,e⟩ := o
    exact (by decide : 7 ∣ 63).trans (e ▸ G.orderOf_dvd_natCard hx)
  by_cases large : 243 ∣ Nat.card G
  · exact sl3No63Large hp z two no large d o
  obtain ⟨P,h⟩ := sl3NineAction hp (by decide : 5 ≤ 7) o d
  obtain ⟨y,m,oy⟩ := sl3NineInCentralizer hp (by decide : 5 ≤ 7) o P
  have c := (centralizer (P : Set G)).card_mul_index
  rw [← relIndex_mul_index (centralizer_le_normalizer (P : Set G)),h,
    ← P.card_eq_index_normalizer,← mul_assoc] at c
  apply sl3SevenNot24 hp z a d
  apply sl3SevenIndexBound hp two d (i:=3) large
  have u := oy.symm.dvd.trans ((centralizer (P : Set G)).orderOf_dvd_natCard m)
  exact (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right u 3) _).trans c.dvd
end
