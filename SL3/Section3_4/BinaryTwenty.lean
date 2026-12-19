import Mathlib.GroupTheory.Transfer
import SL3.Section3_4.PairBlocks

/-! 位数5の非可換な二元を含む有限二次群における位数20の排除。 -/
open Matrix MatrixGroups Subgroup
noncomputable section
local instance sl3TwentyFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

-- 位数20の元の4乗はシロー5部分群を生成する。正規化群が巡回群になり、転送と矛盾する。
theorem sl3BinaryNoTwenty (K : Subgroup SL(2, ℂ)) [Finite K] (a b : K)
    (ha : a^5 = 1) (hb : b^5 = 1) (ne : a*b ≠ b*a) (w : K) (o : orderOf w = 20) : False := by
  obtain ⟨_,⟨e⟩,_⟩ := sl3PairSL2 K (p:=5) (.inl rfl) a b ha hb ne
  have c : Nat.card K = 120 := by
    rw [Nat.card_congr e.toEquiv,← BI120_matrices,card_map_of_injective BD4n_faithful,BI120_cardinality]
  let H := zpowers (w^4)
  have ch : Nat.card H = 5 := by
    rw [Nat.card_zpowers,orderOf_pow' _ (by decide : 4 ≠ 0),o]; decide
  have nd : ¬ 5 ∣ H.index := by
    have t := H.card_mul_index
    rw [ch,c] at t; omega
  let P := (IsPGroup.of_card (show Nat.card H = 5^1 from ch)).toSylow nd
  let N := normalizer (H : Set K)
  let C := centralizer (H : Set K)
  have nt : N ≠ ⊤ := by
    intro eq
    have norm : H.Normal := normalizer_eq_top_iff.mp eq
    have : Unique (Sylow 5 K) := P.unique_of_normal norm
    have mem (x : K) (h : x^5 = 1) : x ∈ H := by
      by_cases u : x = 1
      · rw [u]; exact H.one_mem
      obtain ⟨Q,l⟩ := (IsPGroup.of_card (show Nat.card (zpowers x) = 5^1 from
        (Nat.card_zpowers _).trans (show orderOf x = 5 from orderOf_eq_prime h u))).exists_le_sylow
      rw [Subsingleton.elim Q P] at l
      exact l (mem_zpowers _)
    have : IsCyclic H := isCyclic_zpowers _
    exact ne (congrArg Subtype.val (mul_comm' (⟨a,mem a ha⟩ : H) ⟨b,mem b hb⟩))
  have le : zpowers w ≤ C := by
    apply zpowers_le.mpr
    apply mem_centralizer_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact (((Commute.refl w).pow_left 4).zpow_left i).eq
  have l := le.trans (centralizer_le_normalizer _)
  have d := card_le_of_le l
  rw [Nat.card_zpowers,o] at d
  have i := N.index_mul_card
  rw [c] at i
  have r : N.index % 5 = 1 := by
    have u := card_sylow_modEq_one 5 K
    rw [P.card_eq_index_normalizer] at u; exact u
  have lo := N.one_lt_index_of_ne_top nt
  change 20 ≤ Nat.card N at d
  have hi := Nat.mul_le_mul_left N.index d
  have s : N.index = 6 := by omega
  rw [s] at i
  have eq : zpowers w = N := eq_of_le_of_card_ge l (by rw [Nat.card_zpowers,o]; omega)
  have sub : N ≤ C := eq.ge.trans le
  let f := MonoidHom.transferSylow P sub
  have bad : ¬ 5 ∣ Nat.card f.ker := MonoidHom.not_dvd_card_ker_transferSylow P sub
  have top : f.ker.map e.toMonoidHom = ⊤ := by
    apply sl3BinaryFifths
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    refine ⟨y^5,MonoidHom.mem_ker.mpr ?_,map_pow _ _ _⟩
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard (f y)).trans (show Nat.card P.toSubgroup ∣ 5 from ch.dvd))
  have v := congrArg (fun L : Subgroup BI120_subgroup => Nat.card L) top
  simp only [card_map_of_injective (show Function.Injective e.toMonoidHom from e.injective),card_top] at v
  rw [v,← Nat.card_congr e.toEquiv,c] at bad
  contradiction
end
