import SL3.Section3_4.EightPoints

/-! §3.5 p.50　Cole の結果に必要な位数504の単純群の Sylow 部分群の個数。 -/
open Subgroup Equiv
noncomputable section
local instance sl3ColeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {Γ : Type} [Group Γ] [Finite Γ]

theorem sl3ColeCard {p k : ℕ} [Fact p.Prime] (P : Sylow p Γ)
    (lo : p^k ∣ Nat.card Γ) (hi : ¬ p^(k+1) ∣ Nat.card Γ) : Nat.card (P : Subgroup Γ) = p^k := by
  have h {i : ℕ} := (Fact.out : p.Prime).pow_dvd_iff_le_factorization (k:=i) (Nat.card_pos (α:=Γ)).ne'
  rw [Sylow.card_eq_multiplicity,show (Nat.card Γ).factorization p = k from
    le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge (mt h.mpr hi))) (h.mp lo)]

theorem sl3ColeThree (c : Nat.card Γ = 504) (P : Sylow 3 Γ) :
    Nat.card (P : Subgroup Γ) = 9 := sl3ColeCard (k:=2) P (by rw [c]; decide) (by rw [c]; decide)
theorem sl3ColeSevenCard (c : Nat.card Γ = 504) (P : Sylow 7 Γ) :
    Nat.card (P : Subgroup Γ) = 7 := sl3ColeCard (k:=1) P (by rw [c]; decide) (by rw [c]; decide)

variable [IsSimpleGroup Γ] [Group.IsPerfect Γ]

-- 指数7なら A₇ の中に指数5の部分群を得てしまう。
theorem sl3ColeIndex (c : Nat.card Γ = 504) (H : Subgroup Γ) (nt : H ≠ ⊤) : 8 ≤ H.index := by
  classical
  have d := Subgroup.card_dvd_of_injective _ (sl3CosetInjective H nt)
  rw [c,Nat.card_perm,← index_eq_card] at d
  have low : 7 ≤ H.index := by
    by_contra! h
    have v := d.trans (Nat.factorial_dvd_factorial (show H.index ≤ 6 by omega))
    contradiction
  by_contra! h
  let X := Γ ⧸ H
  let := Fintype.ofFinite X
  have n : Nat.card X = 7 := show H.index = 7 by omega
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card,n]; decide)
  let f := MulAction.toPermHom Γ X
  let u := f.codRestrict (alternatingGroup X) (fun g => Perm.mem_alternatingGroup.mpr
    (Group.Abelianization.commutator_le_ker (Perm.sign.comp f) Group.IsPerfect.mem_commutator))
  have inj : Function.Injective u := fun _ _ e => sl3CosetInjective H nt (congrArg Subtype.val e)
  have a : Nat.card (alternatingGroup X) = 2520 := by rw [nat_card_alternatingGroup,n]; decide
  have : IsSimpleGroup (alternatingGroup X) := alternatingGroup.isSimpleGroup (by rw [n]; decide)
  have i := u.range.index_mul_card
  rw [← Subgroup.map_top,Subgroup.card_map_of_injective inj,card_top,Subgroup.map_top,c,a] at i
  have b := sl3IndexBound u.range (by intro e; rw [e,index_top] at i; contradiction)
  rw [a,show u.range.index = 5 by omega] at b
  contradiction

theorem sl3ColeN3 (c : Nat.card Γ = 504) : Nat.card (Sylow 3 Γ) = 28 := by
  let P : Sylow 3 Γ := Classical.arbitrary _
  let N := normalizer (P : Set Γ)
  have cp := sl3ColeThree c P
  have nt : N ≠ ⊤ := by
    intro h
    have : (P : Subgroup Γ).Normal := normalizer_eq_top_iff.mp h
    rcases Subgroup.Normal.eq_bot_or_eq_top (P : Subgroup Γ) with e|e
    · rw [e,card_bot] at cp; contradiction
    · rw [e,card_top,c] at cp; contradiction
  have low := sl3ColeIndex c N nt
  rw [← P.card_eq_index_normalizer] at low
  have d := P.card_dvd_index
  have i := P.toSubgroup.card_mul_index
  rw [cp,c] at i
  rw [show P.toSubgroup.index = 56 by omega] at d
  have hi := Nat.le_of_dvd (by decide : 0 < 56) d
  have r : Nat.card (Sylow 3 Γ) % 3 = 1 := card_sylow_modEq_one 3 Γ
  have table : ∀ i : Fin 57, 8 ≤ i.val → i.val ∣ 56 → i.val%3 = 1 → i.val = 28 := by decide
  exact table ⟨Nat.card (Sylow 3 Γ),by omega⟩ low d r

-- 8点上の7サイクルの正規化群の元は指数と0の像で決まる。
theorem sl3EightNormalizer (a b : SL3P8) (i : ℕ)
    (ha : a * sl3X8 = sl3X8^i * a) (hb : b * sl3X8 = sl3X8^i * b) (eq : a 0 = b 0) :
    a = b := by
  have h (j : Fin 8) (ne : j ≠ 7) : a j = b j := by
    obtain ⟨k,rfl⟩ := sl3X8orbit j ne
    have u := DFunLike.congr_fun ((show SemiconjBy a sl3X8 (sl3X8^i) from ha).pow_right k.val).eq 0
    have v := DFunLike.congr_fun ((show SemiconjBy b sl3X8 (sl3X8^i) from hb).pow_right k.val).eq 0
    exact u.trans ((congrArg (fun j => ((sl3X8^i)^k.val : SL3P8) j) eq).trans v.symm)
  apply Equiv.ext; intro j
  by_cases ne : j ≠ 7
  · exact h j ne
  obtain ⟨k,hk⟩ := b.surjective (a j)
  by_cases m : k = 7
  · exact hk.symm.trans (congrArg b (show k = j by omega))
  exact (m ((a.injective ((h k m).trans hk)).trans (not_ne_iff.mp ne))).elim

omit [Group.IsPerfect Γ] in
theorem sl3ColeN7 (c : Nat.card Γ = 504) : Nat.card (Sylow 7 Γ) = 36 := by
  classical
  let P : Sylow 7 Γ := Classical.arbitrary _
  let N := normalizer (P : Set Γ)
  have cp := sl3ColeSevenCard c P
  have nt : N ≠ ⊤ := by
    intro h
    have : (P : Subgroup Γ).Normal := normalizer_eq_top_iff.mp h
    rcases Subgroup.Normal.eq_bot_or_eq_top (P : Subgroup Γ) with e|e
    · rw [e,card_bot] at cp; contradiction
    · rw [e,card_top,c] at cp; contradiction
  have d := P.card_dvd_index
  have i := P.toSubgroup.card_mul_index
  rw [cp,c] at i
  rw [show P.toSubgroup.index = 72 by omega] at d
  have hi := Nat.le_of_dvd (by decide : 0 < 72) d
  have r : Nat.card (Sylow 7 Γ) % 7 = 1 := card_sylow_modEq_one 7 Γ
  have low : 1 < Nat.card (Sylow 7 Γ) := P.card_eq_index_normalizer.symm ▸ N.one_lt_index_of_ne_top nt
  have table : ∀ j : Fin 73, 1 < j.val → j.val ∣ 72 → j.val%7 = 1 →
      j.val = 8 ∨ j.val = 36 := by decide
  rcases table ⟨Nat.card (Sylow 7 Γ),by omega⟩ low d r with h|h
  · change Nat.card (Sylow 7 Γ) = 8 at h
    rw [P.card_eq_index_normalizer] at h
    let X := Γ ⧸ N
    let := Fintype.ofFinite X
    let e : X ≃ Fin 8 := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact h)
    let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Γ X)
    have fi : Function.Injective f := e.permCongrHom.injective.comp (sl3CosetInjective N nt)
    obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card' 7 cp.symm.dvd
    let x := P.toSubgroup.subtype w
    have ox : orderOf x = 7 := (orderOf_injective _ P.toSubgroup.subtype_injective w).trans hw
    have px : zpowers x = P.toSubgroup := Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr w.property)
      (by rw [Nat.card_zpowers,ox,cp])
    have cyc (g : SL3P8) (o : orderOf g = 7) : g.cycleType = {7} := by
      have t := Perm.isCycle_of_prime_order' (σ:=g) (by rw [o]; decide) (by rw [o]; decide)
      rw [t.cycleType,← t.orderOf,o]
    obtain ⟨u,hu⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq
      ((cyc _ ((orderOf_injective f fi x).trans ox)).trans (cyc _ sl3X8ord).symm))
    let g := (MulAut.conj u).toMonoidHom.comp f
    have gi : Function.Injective g := (MulAut.conj u).injective.comp fi
    have gx : g x = sl3X8 := hu
    have a (b : N) : ∃ k : Fin 7, g b * sl3X8 = sl3X8^k.val * g b := by
      have m : b.val*x*b.val⁻¹ ∈ zpowers x := by
        rw [px]; exact (mem_normalizer_iff.mp b.property x).mp w.property
      obtain ⟨k,hk,q⟩ := sl3PowerRange (orderOf_dvd_iff_pow_eq_one.mp ox.dvd)
        (by intro r; rw [r,orderOf_one] at ox; contradiction) m
      exact ⟨⟨k,hk⟩,by simpa only [map_mul,map_pow,gx] using congrArg g (mul_inv_eq_iff_eq_mul.mp q.symm)⟩
    choose k hk using a
    have b := Nat.card_le_card_of_injective (fun b : N => (k b,g b 0)) (by
      intro s t eq
      have v := hk s
      rw [show k s = k t from congrArg Prod.fst eq] at v
      exact Subtype.ext (gi (sl3EightNormalizer _ _ _ v (hk t) (congrArg Prod.snd eq))))
    have n := N.index_mul_card
    change N.index = 8 at h
    rw [h,c] at n
    rw [Nat.card_prod,Nat.card_fin,Nat.card_fin] at b
    omega
  · exact h

end
