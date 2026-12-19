import SL3.Section3_4.SylowFilter
import SL3.Section3_5.ColeSylow

/-! 位数288の完全単純群の排除。転送でシロー3部分群の正規化群の作用を決定する。 -/
open Subgroup MulAction
noncomputable section
variable {Γ : Type} [Group Γ] [Finite Γ] [Group.IsPerfect Γ]

-- 完全群の可換シロー部分群では、正規化群全体が固定する元は単位元だけである。
theorem sl3TransferFixed {p : ℕ} [Fact p.Prime] (P : Sylow p Γ)
    [IsMulCommutative P.toSubgroup] {x : Γ} (m : x ∈ P)
    (fixed : ∀ g ∈ normalizer (P : Set Γ), Commute g x) : x = 1 := by
  let H := P.toSubgroup
  let : CommGroup H := { (inferInstance : Group H) with mul_comm := mul_comm' }
  have key (k : ℕ) (b : Γ) (u : b⁻¹*x^k*b ∈ H) : b⁻¹*x^k*b = x^k := by
    obtain ⟨a,ha,e⟩ := P.conj_eq_normalizer_conj_of_mem _ b (H.pow_mem m k) u
    exact e.trans ((fixed a ha).pow_right k).inv_mul_cancel
  let f := MonoidHom.id H
  have t : f.transfer x = 1 :=
    Group.Abelianization.commutator_le_ker f.transfer Group.IsPerfect.mem_commutator
  rw [MonoidHom.transfer_eq_pow f x key] at t
  have d : orderOf x ∣ H.index := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val t : x^H.index = 1)
  obtain ⟨k,hk⟩ := P.isPGroup.exists_card_eq
  have a := H.orderOf_dvd_natCard m
  change Nat.card H = p^k at hk
  rw [hk] at a
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k) a d)

-- 正規化群での指数が2なら、非自明な剰余類は反転で作用し、全ての巡回部分群を保つ。
theorem sl3TransferInversion {p : ℕ} [Fact p.Prime] (P : Sylow p Γ)
    [IsMulCommutative P.toSubgroup] (two : P.toSubgroup.relIndex (normalizer (P : Set Γ)) = 2)
    {x : Γ} (m : x ∈ P) : normalizer (P : Set Γ) ≤ normalizer (zpowers x : Set Γ) := by
  let H := P.toSubgroup
  let N := normalizer (P : Set Γ)
  have ab {a b : Γ} (ha : a ∈ H) (hb : b ∈ H) : Commute a b :=
    congrArg Subtype.val (mul_comm' (⟨a,ha⟩ : H) ⟨b,hb⟩)
  obtain ⟨a,ha,cos⟩ := relIndex_eq_two_iff.mp two
  have sq : a^2 ∈ H := sq_mem_of_index_two two (⟨a,ha⟩ : N)
  let y := a*x*a⁻¹
  have my : y ∈ H := (mem_normalizer_iff.mp ha x).mp m
  have ay : a*y*a⁻¹ = x := by
    change MulAut.conj a (MulAut.conj a x) = x
    rw [← MulAut.mul_apply,← map_mul,← pow_two,MulAut.conj_apply,(ab sq m).eq,mul_inv_cancel_right]
  have az : Commute a (x*y) := by
    apply mul_inv_eq_iff_eq_mul.mp
    change MulAut.conj a (x*y) = _
    rw [map_mul,MulAut.conj_apply,MulAut.conj_apply,ay]
    exact (ab my m).eq
  have z : x*y = 1 := by
    apply sl3TransferFixed P (H.mul_mem m my)
    intro b hb
    rcases cos b hb with ⟨h,_⟩|⟨h,_⟩
    · simpa using (ab h (H.mul_mem m my)).mul_left az.inv_left
    · exact ab h (H.mul_mem m my)
  have na : a ∈ normalizer (zpowers x : Set Γ) := by
    rw [mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
    change zpowers y = _
    rw [show y = x⁻¹ from (inv_eq_of_mul_eq_one_right z).symm,zpowers_inv]
  have incl : H ≤ normalizer (zpowers x : Set Γ) := by
    intro b hb
    rw [mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
    change zpowers (b*x*b⁻¹) = _
    rw [(ab hb m).eq,mul_inv_cancel_right]
  intro b hb
  rcases cos b hb with ⟨h,_⟩|⟨h,_⟩
  · exact (normalizer (zpowers x : Set Γ)).mul_mem_cancel_right na |>.mp (incl h)
  · exact incl h

variable [IsSimpleGroup Γ]

-- 指数16のシロー正規化群を含む真部分群は正規化群に等しい。
omit [Group.IsPerfect Γ] in
theorem sl3IndexSixteenMaximal {p : ℕ} [Fact p.Prime] (P : Sylow p Γ)
    (i : (normalizer (P : Set Γ)).index = 16) (c : Nat.card Γ = 288)
    {K : Subgroup Γ} (nt : K ≠ ⊤) (le : normalizer (P : Set Γ) ≤ K) :
    K ≤ normalizer (P : Set Γ) := by
  let N := normalizer (P : Set Γ)
  have big : 4 < K.index := by
    by_contra! h
    have v := (sl3IndexBound K nt).trans (Nat.factorial_le h)
    rw [c] at v; contradiction
  have t : N.relIndex K * K.index = 16 := (relIndex_mul_index le).trans i
  have d : N.relIndex K ∣ 16 := ⟨_,t.symm⟩
  have u := Nat.mul_le_mul_left (N.relIndex K) (show 5 ≤ K.index by omega)
  have a : N.relIndex K = 1 ∨ N.relIndex K = 2 := by
    have hi : N.relIndex K ≤ 3 := by omega
    interval_cases e : N.relIndex K <;> first | decide | contradiction
  rcases a with a|a
  · exact relIndex_eq_one.mp a
  have w := (normal_subgroupOf_iff_le_normalizer le).mp (normal_of_index_eq_two a)
  rwa [P.normalizer_normalizer] at w

-- 位数288なら異なるシロー3部分群は単位元しか共有しない。
-- すると16個のうち1個を除く15個に位数9の群が自由に作用することになり矛盾する。
theorem sl3Not288 (c : Nat.card Γ = 288) : False := by
  let X := Sylow 3 Γ
  let P : Sylow 3 Γ := Classical.arbitrary _
  have test := sl3SylowFilter (show 3 ∣ Nat.card Γ by rw [c]; decide) P
  rw [c] at test
  have n : Nat.card X = 16 := by
    have t := test.2.2.2.1
    have table : ∀ i : Fin 96, sl3SylowTest 288 3 i.val → i.val = 16 := by decide
    exact table ⟨Nat.card (Sylow 3 Γ),by omega⟩ test
  have card (Q : Sylow 3 Γ) : Nat.card Q.toSubgroup = 9 :=
    sl3ColeCard (k:=2) Q (by rw [c]; decide) (by rw [c]; decide)
  have ab (Q : Sylow 3 Γ) := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=3) (card Q)
  let N := normalizer (P : Set Γ)
  have i : N.index = 16 := P.card_eq_index_normalizer.symm.trans n
  have two : P.toSubgroup.relIndex N = 2 := by
    have a := P.toSubgroup.relIndex_mul_card N
    rw [inf_eq_left.mpr (show P.toSubgroup ≤ N from le_normalizer),card] at a
    have b := N.index_mul_card
    rw [c,i] at b
    omega
  have free (Q : X) (ne : Q ≠ P) : Function.Injective (fun t : P.toSubgroup => t.val • Q) := by
    intro s t e
    change s.val • Q = t.val • Q at e
    let x := t.val⁻¹*s.val
    have m : x ∈ P.toSubgroup := P.toSubgroup.mul_mem (P.toSubgroup.inv_mem t.property) s.property
    have u : x ∈ normalizer (Q : Set Γ) :=
      Sylow.smul_eq_iff_mem_normalizer.mp (by unfold x; rw [mul_smul,e,inv_smul_smul])
    have mx : x ∈ Q.toSubgroup := by
      have r : x ∈ P.toSubgroup ⊓ normalizer (Q : Set Γ) := ⟨m,u⟩
      rw [P.isPGroup.inf_normalizer_sylow Q] at r
      exact r.2
    by_contra h
    have nt : normalizer (zpowers x : Set Γ) ≠ ⊤ := by
      intro eq
      have : (zpowers x).Normal := normalizer_eq_top_iff.mp eq
      rcases Subgroup.Normal.eq_bot_or_eq_top (zpowers x) with b|b
      · exact h (Subtype.ext (inv_mul_eq_one.mp (zpowers_eq_bot.mp b)).symm)
      have d := card_dvd_of_le (show zpowers x ≤ P.toSubgroup from zpowers_le.mpr m)
      rw [b,card_top,c,card] at d; contradiction
    have : IsMulCommutative P.toSubgroup := ab P
    have w := sl3IndexSixteenMaximal P i c nt (sl3TransferInversion P two m)
    have l : Q.toSubgroup ≤ normalizer (zpowers x : Set Γ) := by
      have : IsMulCommutative Q.toSubgroup := ab Q
      intro b hb
      have k : Commute b x := congrArg Subtype.val
        (mul_comm' (⟨b,hb⟩ : Q.toSubgroup) ⟨x,mx⟩)
      rw [mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
      change zpowers (b*x*b⁻¹) = _
      rw [k.eq,mul_inv_cancel_right]
    have f : P ∈ fixedPoints Q.toSubgroup X :=
      fun z => Sylow.smul_eq_iff_mem_normalizer.mpr (w (l z.property))
    exact ne (Sylow.ext (Q.maximal_isPGroup.eq_of_le P.isPGroup
      (Q.isPGroup.sylow_mem_fixedPoints_iff.mp f)))
  let B : Set X := {P}ᶜ
  have cb : B.ncard = 15 := by unfold B; rw [Set.ncard_compl,Set.ncard_singleton,n]
  obtain ⟨Q,hQ⟩ := (Set.ncard_pos (Set.toFinite B)).mp (show 0 < B.ncard by omega)
  let O := fun R : X => Set.range (fun t : P.toSubgroup => t.val • R)
  have co (R : X) (r : R ≠ P) : (O R).ncard = 9 :=
    (Set.ncard_range_of_injective (free R r)).trans (card P)
  have cq := co Q hQ
  obtain ⟨R,hr,hout⟩ := Set.not_subset.mp (show ¬ B ⊆ O Q from fun h => by
    have := Set.ncard_le_ncard h; omega)
  have dis : Disjoint (O Q) (O R) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,e⟩
    change b.val • R = a.val • Q at e
    exact hout ⟨b⁻¹*a,by change (b.val⁻¹*a.val) • Q = R; rw [mul_smul,← e,inv_smul_smul]⟩
  have v := Set.ncard_le_card (O Q ∪ O R)
  rw [Set.ncard_union_eq dis,cq,co R hr,n] at v
  contradiction
end
