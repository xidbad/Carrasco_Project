import SL3.Section3_4.SylowFilter

/-! 位数 p のシロー部分群が p+1 個ある場合の置換作用。 -/
open Subgroup MulAction
noncomputable section
variable {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]

-- 位数が素数の群では非単位元が群全体を生成する。
omit [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ] in
theorem sl3PrimeGenerator {H : Subgroup Γ} {p : ℕ} (pr : p.Prime)
    (c : Nat.card H = p) {x : Γ} (m : x ∈ H) (ne : x ≠ 1) : zpowers x = H := by
  have : Finite H := Nat.finite_of_card_ne_zero (c ▸ pr.ne_zero)
  have t := H.orderOf_dvd_natCard m
  rw [c] at t
  exact Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr m) (by
    rw [Nat.card_zpowers,c,(pr.eq_one_or_self_of_dvd _ t).resolve_left (mt orderOf_eq_one_iff.mp ne)])

-- 位数 p のシロー部分群 P は、他のシロー p 部分群の上で自由に作用する。
omit [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ] in
theorem sl3PrimeOrbit {p : ℕ} (pr : p.Prime) {P Q : Sylow p Γ}
    (c : Nat.card P.toSubgroup = p) (ne : Q ≠ P) :
    Function.Injective (fun x : P.toSubgroup => x.val • Q) := by
  intro x y e
  change x.val • Q = y.val • Q at e
  have m : (y.val⁻¹*x.val) • Q = Q := by rw [mul_smul,e,inv_smul_smul]
  by_contra h
  have nz : y.val⁻¹*x.val ≠ 1 := fun u => h (Subtype.ext (inv_mul_eq_one.mp u).symm)
  have eq := sl3PrimeGenerator pr c (P.toSubgroup.mul_mem (P.toSubgroup.inv_mem y.property) x.property) nz
  have le : P.toSubgroup ≤ normalizer (Q : Set Γ) := by
    rw [← eq]; exact zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp m)
  have f : Q ∈ fixedPoints P.toSubgroup (Sylow p Γ) :=
    fun z => Sylow.smul_eq_iff_mem_normalizer.mpr (le z.property)
  exact ne (Sylow.ext (P.maximal_isPGroup.eq_of_le Q.isPGroup
    (P.isPGroup.sylow_mem_fixedPoints_iff.mp f)).symm)

-- p=7,11 でシロー部分群が p+1 個なら、正規化群は奇数位数になる。
-- 対合が存在すると偶置換なので P 以外に少なくとも2点を固定し、全点を固定してしまう。
theorem sl3PrimeAction {p : ℕ} (pr : p.Prime) (cases : p = 7 ∨ p = 11)
    (P : Sylow p Γ) (c : Nat.card P.toSubgroup = p) (n : Nat.card (Sylow p Γ) = p+1) :
    ¬ 2 ∣ Nat.card (normalizer (P : Set Γ)) := by
  intro even
  have : Fact p.Prime := ⟨pr⟩
  let N := normalizer (P : Set Γ)
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' 2 even
  let y := a.val
  have o : orderOf y = 2 := (orderOf_injective N.subtype N.subtype_injective a).trans ha
  let f := MulAction.toPermHom Γ (Sylow p Γ)
  let S := Function.fixedPoints (f y)
  have fixP : P ∈ S := Sylow.smul_eq_iff_mem_normalizer.mpr a.property
  have s := sl3EvenAction (X:=Sylow p Γ) o
  rw [n] at s
  change (-1 : ℤˣ)^((p+1-Nat.card S)/2) = 1 at s
  have big : 2 < S.ncard := by
    rw [← Nat.card_coe_set_eq]
    by_contra! h
    have l : 0 < Nat.card S := Nat.card_pos_iff.mpr ⟨⟨_,fixP⟩,inferInstance⟩
    rcases cases with rfl|rfl <;> interval_cases k : Nat.card S <;> revert s <;> decide
  have lo : 1 < (S \ {P}).ncard := by rw [Set.ncard_sdiff_singleton_of_mem fixP]; omega
  have many : ¬ (S \ {P}).ncard ≤ 1 := not_le.mpr lo
  rw [Set.ncard_le_one] at many
  push Not at many
  obtain ⟨Q,hQ,R,hR,ne⟩ := many
  let g := fun x : P.toSubgroup => x.val • Q
  have inj := sl3PrimeOrbit pr c (show Q ≠ P from hQ.2)
  have range : Set.range g = ({P} : Set (Sylow p Γ))ᶜ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨x,rfl⟩ e
      have b : x.val • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer x.property)
      exact hQ.2 (smul_left_cancel x.val ((show x.val • Q = P from e).trans b.symm))
    · rw [Set.ncard_compl,Set.ncard_singleton,n,Set.ncard_range_of_injective inj,c]; omega
  obtain ⟨x,hx⟩ := (show R ∈ Set.range g by rw [range]; exact hR.2)
  have ny := mem_normalizer_iff.mp a.property
  have comm : y*x.val*y⁻¹ = x.val := by
    have v : y • Q = Q := hQ.1
    have w : y • R = R := hR.1
    have u : (y*x.val*y⁻¹) • Q = x.val • Q := by
      rw [mul_smul,inv_smul_eq_iff.mpr v.symm,mul_smul,show x.val • Q = R from hx,w]
    exact congrArg Subtype.val (inj (a₁:=⟨_,(ny _).mp x.property⟩) (a₂:=x) u)
  have gen := sl3PrimeGenerator pr c x.property (by
    intro e; change x.val • Q = R at hx; rw [e,one_smul] at hx; contradiction)
  have all : y ∈ f.ker := by
    apply MonoidHom.mem_ker.mpr
    apply Equiv.ext
    intro B
    by_cases b : B = P
    · subst B; exact fixP
    obtain ⟨t,rfl⟩ := (show B ∈ Set.range g by rw [range]; exact b)
    have m : t.val ∈ zpowers x.val := gen.ge t.property
    obtain ⟨k,hk⟩ := m
    have r : Commute y x.val := mul_inv_eq_iff_eq_mul.mp comm
    change y • (t.val • Q) = t.val • Q
    rw [← hk,← mul_smul,(r.zpow_right k).eq,mul_smul,show y • Q = Q from hQ.1]
  rcases Subgroup.Normal.eq_bot_or_eq_top f.ker with e|e
  · rw [e,mem_bot] at all; rw [all,orderOf_one] at o; contradiction
  have t : N = ⊤ := top_unique fun b _ => Sylow.smul_eq_iff_mem_normalizer.mp
    (DFunLike.congr_fun (MonoidHom.mem_ker.mp (show b ∈ f.ker by rw [e]; trivial)) P)
  have j := P.card_eq_index_normalizer
  change Nat.card (Sylow p Γ) = N.index at j
  rw [n,t,index_top] at j
  omega
end
