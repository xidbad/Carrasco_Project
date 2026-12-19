import SL3.Section3_4.SmallSimple
import SL3.Section3_4.Permutations

/-! §3.4.2　位数168の単純群を Sylow 7 部分群への作用で表す。 -/
open Equiv Subgroup MulAction
noncomputable section
local instance sl3EightPointsSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev SL3P8 := Perm (Fin 8)
def sl3X8 : SL3P8 := ⟨![1,2,3,4,5,6,0,7], ![6,0,1,2,3,4,5,7], by decide, by decide⟩
def sl3Y8 : SL3P8 := ⟨![0,2,4,6,1,3,5,7], ![0,4,1,5,2,6,3,7], by decide, by decide⟩
def sl3Z8 : SL3P8 := ⟨![7,3,5,1,6,2,4,0], ![7,3,5,1,6,2,4,0], by decide, by decide⟩

theorem sl3X8ord : orderOf sl3X8 = 7 := orderOf_eq_prime (by decide) (by decide)
theorem sl3Y8ord : orderOf sl3Y8 = 3 := orderOf_eq_prime (by decide) (by decide)
theorem sl3X8orbit (i : Fin 8) (h : i ≠ 7) : ∃ k : Fin 7, (sl3X8 ^ k.val) 0 = i := by
  revert i; decide

variable {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]

-- 転送準同型を使い、素数位数の Sylow 部分群に非自明に作用する元を得る。
omit [IsSimpleGroup Γ] in
theorem sl3SylowPower {p : ℕ} [Fact p.Prime] {x : Γ} (o : orderOf x = p)
    (no : ¬ p*p ∣ Nat.card Γ) :
    ∃ a : Γ, ∃ i < p, i ≠ 1 ∧ a*x*a⁻¹ = x^i := by
  have c := (Nat.card_zpowers x).trans o
  have v : ¬ p ∣ (zpowers x).index := by
    intro m
    apply no
    rw [← (zpowers x).card_mul_index,c]; exact Nat.mul_dvd_mul_left _ m
  let P : Sylow p Γ := (IsPGroup.of_card (show Nat.card (zpowers x) = p^1 by rw [pow_one,c])).toSylow v
  have : IsCyclic (P : Subgroup Γ) := Subgroup.isCyclic_zpowers x
  by_contra bad
  have cent : normalizer (P : Set Γ) ≤ centralizer (P : Set Γ) := by
    intro a ha
    have m := (mem_normalizer_iff.mp (show a ∈ normalizer (zpowers x : Set Γ) from ha) x).mp (mem_zpowers x)
    have ne : x ≠ 1 := by intro e; rw [e,orderOf_one] at o; exact (Fact.out : p.Prime).ne_one o.symm
    obtain ⟨i,hi,e⟩ := sl3PowerRange (orderOf_dvd_iff_pow_eq_one.mp o.dvd) ne m
    have eq : i = 1 := Classical.byContradiction fun h => bad ⟨a,i,hi,h,e.symm⟩
    rw [eq,pow_one] at e
    have comm : Commute a x := mul_inv_eq_iff_eq_mul.mp e.symm
    apply mem_centralizer_iff.mpr
    rintro _ ⟨k,rfl⟩
    exact (comm.symm.zpow_left k).eq
  have t := MonoidHom.not_dvd_card_ker_transferSylow P cent
  have ker : (MonoidHom.transferSylow P cent).ker = ⊤ := top_unique
    (fun _ _ => Group.Abelianization.commutator_le_ker _ Group.IsPerfect.mem_commutator)
  rw [ker,card_top,← o] at t
  exact t (orderOf_dvd_natCard x)

omit [Group.IsPerfect Γ] in
theorem sl3Order168Action (c : Nat.card Γ = 168) :
    ∃ f : Γ →* SL3P8, Function.Injective f ∧ sl3X8 ∈ f.range ∧
      ∀ a : Γ, ∀ i : Fin 8, f a i = i → a^21 = 1 := by
  classical
  let P : Sylow 7 Γ := Classical.arbitrary _
  let N := normalizer (P : Set Γ)
  have cp : Nat.card (P : Subgroup Γ) = 7 := by
    have hp {k : ℕ} := (by decide : Nat.Prime 7).pow_dvd_iff_le_factorization (k:=k) (by decide : 168 ≠ 0)
    have lo : 1 ≤ (168 : ℕ).factorization 7 := hp.mp (by decide)
    have hi : ¬ 2 ≤ (168 : ℕ).factorization 7 := mt hp.mpr (by decide)
    rw [Sylow.card_eq_multiplicity,c,show (168 : ℕ).factorization 7 = 1 by omega,pow_one]
  have nt : N ≠ ⊤ := by
    intro h
    have : (P : Subgroup Γ).Normal := normalizer_eq_top_iff.mp h
    rcases Subgroup.Normal.eq_bot_or_eq_top (P : Subgroup Γ) with e|e
    · rw [e,card_bot] at cp; contradiction
    · rw [e,card_top,c] at cp; contradiction
  have d : N.index ∣ 24 := by
    have u : 7 ∣ Nat.card N := cp ▸ Subgroup.card_dvd_of_le
      (show (P : Subgroup Γ) ≤ N from le_normalizer)
    apply Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 7)
    exact (Nat.mul_dvd_mul_left _ u).trans (dvd_of_eq (N.index_mul_card.trans c))
  have r : N.index % 7 = 1 := by
    have e := card_sylow_modEq_one 7 Γ
    rw [Sylow.card_eq_index_normalizer P] at e
    exact e
  have n : N.index = 8 := by
    have := Nat.le_of_dvd (by decide : 0 < 24) d
    have := N.one_lt_index_of_ne_top nt
    rcases (show N.index = 8 ∨ N.index = 15 ∨ N.index = 22 by omega) with h|h|h <;>
      rw [h] at d ⊢ <;> contradiction
  have nc : Nat.card N = 21 := by have := N.index_mul_card; rw [n,c] at this; omega
  let X := Γ ⧸ N
  let := Fintype.ofFinite X
  let e : X ≃ Fin 8 := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact n)
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Γ X)
  have fi : Function.Injective f := e.permCongrHom.injective.comp (sl3CosetInjective N nt)
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 7 (show 7 ∣ Nat.card Γ by rw [c]; decide)
  have ox := (orderOf_injective f fi x).trans hx
  have cyc (g : SL3P8) (o : orderOf g = 7) : g.cycleType = {7} := by
    have t := Perm.isCycle_of_prime_order' (σ:=g) (by rw [o]; decide) (by rw [o]; decide)
    rw [t.cycleType,← t.orderOf,o]
  obtain ⟨u,hu⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq ((cyc _ ox).trans (cyc _ sl3X8ord).symm))
  refine ⟨(MulAut.conj u).toMonoidHom.comp f,(MulAut.conj u).injective.comp fi,⟨x,hu⟩,?_⟩
  intro a i h
  let v := e.trans u
  change v (a • (v.symm i)) = i at h
  have m : a • v.symm i = v.symm i := v.injective (h.trans (v.apply_symm_apply i).symm)
  generalize v.symm i = z at m
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective z
  change QuotientGroup.mk (a*b) = (QuotientGroup.mk b : X) at m
  have k : b⁻¹*a*b ∈ N := by rw [mul_assoc]; exact QuotientGroup.eq.mp m.symm
  have l := N.orderOf_dvd_natCard k
  rw [show b⁻¹*a*b = (MulAut.conj b⁻¹).toMonoidHom a by change _ = b⁻¹*a*(b⁻¹)⁻¹; rw [inv_inv]] at l
  change orderOf ((MulAut.conj b⁻¹).toMonoidHom a) ∣ Nat.card N at l
  rw [orderOf_injective _ (MulAut.conj b⁻¹).injective,nc] at l
  exact orderOf_dvd_iff_pow_eq_one.mp l

omit [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ] in
theorem sl3IteratePower {x a : Γ} {i : ℕ} (e : a*x*a⁻¹ = x^i) (n : ℕ) :
    a^n*x*(a^n)⁻¹ = x^(i^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',_root_.mul_inv_rev,show a*a^n*x*((a^n)⁻¹*a⁻¹) =
        a*(a^n*x*(a^n)⁻¹)*a⁻¹ by simp only [mul_assoc],ih,pow_succ' i,pow_mul]
    exact (map_pow (MulAut.conj a) x (i^n)).trans (congrArg (· ^ (i^n)) e)

theorem sl3Order168Normal (c : Nat.card Γ = 168) (f : Γ →* SL3P8) (inj : Function.Injective f)
    (fix : ∀ a : Γ, ∀ i : Fin 8, f a i = i → a^21 = 1) (xm : sl3X8 ∈ f.range) :
    sl3Y8 ∈ f.range := by
  obtain ⟨x,hx⟩ := xm
  have o : orderOf x = 7 := by rw [← orderOf_injective f inj,hx,sl3X8ord]
  obtain ⟨a,i,hi,ne,e⟩ := sl3SylowPower o (by rw [c]; decide)
  have eq : f a * sl3X8 * (f a)⁻¹ = sl3X8^i := by
    simpa only [map_mul,map_inv,map_pow,hx] using congrArg f e
  have nz : i ≠ 0 := by
    intro h
    rw [h,pow_zero] at e
    have t : x = 1 := (MulAut.conj a).injective (e.trans (map_one _).symm)
    rw [t,orderOf_one] at o; contradiction
  have inv : f a 7 = 7 := by
    have h : (sl3X8^i) (f a 7) = f a 7 := by
      rw [← eq]; simp [show sl3X8 7 = 7 by decide]
    have table : ∀ n : Fin 7, n.val ≠ 0 → ∀ j : Fin 8, (sl3X8^n.val) j = j → j = 7 := by decide
    exact table ⟨i,hi⟩ nz _ h
  have h := sl3IteratePower e 21
  rw [fix a 7 inv,one_mul,inv_one,mul_one,← pow_mod_orderOf,o] at h
  have r : i^21 % 7 = 1 := by
    have v := congrArg f h
    rw [map_pow,hx] at v
    have table : ∀ n : Fin 7, sl3X8 = sl3X8^n.val → n.val = 1 := by decide
    exact table ⟨_,Nat.mod_lt _ (by decide : 0 < 7)⟩ v
  have alt : i = 2 ∨ i = 4 := by
    interval_cases i <;> first | decide | contradiction | revert r; decide
  obtain ⟨b,hb⟩ : ∃ b : Γ, b*x*b⁻¹ = x^2 := by
    rcases alt with rfl|rfl
    · exact ⟨a,e⟩
    · refine ⟨a^2,?_⟩
      rw [sl3IteratePower e,← pow_mod_orderOf,o]; rfl
  have rel : f b * sl3X8 = sl3X8^2 * f b := by
    simpa only [map_mul,map_pow,hx] using congrArg f (mul_inv_eq_iff_eq_mul.mp hb)
  have u : f b 7 = 7 := by
    have h : (sl3X8^2) (f b 7) = f b 7 := (DFunLike.congr_fun rel 7).symm
    exact (by decide : ∀ j : Fin 8, (sl3X8^2) j = j → j = 7) _ h
  obtain ⟨k,hk⟩ := sl3X8orbit (f b 0) (by rw [← u]; exact (f b).injective.ne (by decide))
  have same : f b = sl3X8^k.val * sl3Y8 := by
    have nn : sl3Y8 * sl3X8 = sl3X8^2 * sl3Y8 := by decide
    have v : (sl3X8^k.val * sl3Y8) * sl3X8 = sl3X8^2 * (sl3X8^k.val * sl3Y8) := by
      rw [mul_assoc,nn,← mul_assoc,← mul_assoc, (Commute.refl sl3X8 |>.pow_pow k.val 2).eq]
    apply Equiv.ext; intro j
    by_cases h : j = 7
    · rw [h,u]
      exact (by decide : ∀ k : Fin 7, 7 = (sl3X8^k.val * sl3Y8) 7) k
    obtain ⟨l,rfl⟩ := sl3X8orbit j h
    have h1 := DFunLike.congr_fun ((show SemiconjBy (f b) sl3X8 (sl3X8^2) from rel).pow_right l.val).eq 0
    have h2 := DFunLike.congr_fun ((show SemiconjBy (sl3X8^k.val * sl3Y8) sl3X8 (sl3X8^2) from v).pow_right l.val).eq 0
    exact h1.trans ((congrArg (fun v => ((sl3X8^2)^l.val : SL3P8) v) hk.symm).trans h2.symm)
  exact (f.range.mul_mem_cancel_left (f.range.pow_mem (show sl3X8 ∈ f.range from ⟨x,hx⟩) k.val)).mp
    ⟨b,same⟩

end
