import SL3.Section3_4.FiveSylow

/-! 巡回シロー部分群の正規化群が固有値に及ぼす作用を数える。 -/
open Matrix Subgroup
noncomputable section
variable {G : Subgroup SL3C} [Finite G] {p : ℕ} [Fact p.Prime]

-- 巡回 p 部分群では、同時対角化で得られる三つの指標の少なくとも一つは忠実である。
theorem sl3FaithfulEntry (P : Subgroup G) [IsCyclic P] (h : IsPGroup p P)
    (d : p ∣ Nat.card P) :
    ∃ (f : G →* SL3C) (a : P → Vec3C) (i : Fin 3),
      (∀ x : P, (f x.val).val = diagonal (a x)) ∧ Function.Injective (fun x => a x i) := by
  let K := P.map G.subtype
  have : Finite K := Set.finite_coe_iff.mpr ((Set.toFinite (P : Set G)).image G.subtype)
  have c : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact congrArg (G.subtype.comp P.subtype) (mul_comm' (⟨a,ha⟩ : P) ⟨b,hb⟩)
  obtain ⟨A,u⟩ := sl3SimultaneousDiagonal c
  let f := (MulAut.conj A).toMonoidHom.comp (G.subtype.comp P.subtype)
  choose a ha using fun x : P => u _ (show G.subtype x.val ∈ K from mem_map_of_mem _ x.property)
  have diag (x : P) : (f x).val = diagonal (a x) := ha x
  have one : a 1 = fun _ => 1 := by
    have e := diag 1
    rw [map_one,SpecialLinearGroup.coe_one] at e
    funext i
    simpa using congrFun (congrFun e.symm i) i
  have mul (x y : P) : a (x*y) = a x * a y := by
    have e := diag (x*y)
    rw [map_mul,SpecialLinearGroup.coe_mul,diag,diag,diagonal_mul_diagonal] at e
    funext i
    simpa using congrFun (congrFun e.symm i) i
  obtain ⟨x,o⟩ := exists_prime_orderOf_dvd_card' p d
  obtain ⟨i,ne⟩ : ∃ i, a x i ≠ 1 := by
    by_contra! eq
    have e : f x = 1 := Subtype.ext (by
      rw [diag,SpecialLinearGroup.coe_one,← diagonal_one]
      exact congrArg diagonal (funext eq))
    have inj : Function.Injective f := (MulAut.conj A).injective.comp
      (G.subtype_injective.comp P.subtype_injective)
    have t := inj (e.trans (map_one f).symm)
    rw [t,orderOf_one] at o
    exact (Fact.out : p.Prime).ne_one o.symm
  let χ : P →* ℂ := {
    toFun y := a y i
    map_one' := by simp [one]
    map_mul' y z := by rw [mul,Pi.mul_apply] }
  refine ⟨(MulAut.conj A).toMonoidHom.comp G.subtype,a,i,diag,?_⟩
  change Function.Injective χ
  rw [← MonoidHom.ker_eq_bot_iff]
  by_contra bad
  have : Nontrivial χ.ker := Finite.one_lt_card_iff_nontrivial.mp
    (χ.ker.one_lt_card_iff_ne_bot.mpr bad)
  have le : zpowers x ≤ χ.ker := IsCyclic.subgroup_le_iff_card_dvd.mpr (by
    rw [Nat.card_zpowers,o]
    exact (h.to_subgroup χ.ker).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  exact ne (le (mem_zpowers x))

-- 正規化群による共役で忠実な指標が移る先は三つしかない。
theorem sl3PrimeActionBound (P : Sylow p G) [IsCyclic P.toSubgroup] (d : p ∣ Nat.card G) :
    (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) ≤ 3 := by
  obtain ⟨f,a,i,diag,inj⟩ := sl3FaithfulEntry P.toSubgroup P.isPGroup (P.dvd_card_of_dvd_card d)
  let H := P.toSubgroup
  let F := H.normalizerMonoidHom
  have act (u : F.range) : ∃ j : Fin 3, ∀ x : H, a (u.val x) i = a x j := by
    obtain ⟨g,e⟩ := u.property
    let M := f g.val
    obtain ⟨j,nz⟩ : ∃ j, M.val i j ≠ 0 := by
      by_contra! z
      have v := congrArg (fun t : SL3C => t.val i i) (mul_inv_cancel M)
      simp only [SpecialLinearGroup.coe_mul,Matrix.mul_apply,z,zero_mul,Finset.sum_const_zero,SpecialLinearGroup.coe_one,one_apply_eq] at v
      exact zero_ne_one v
    refine ⟨j,fun x => ?_⟩
    rw [← e]
    have m : f (F g x).val * M = M * f x.val := by
      change f (g.val*x.val*g.val⁻¹) * f g.val = _
      rw [← map_mul,inv_mul_cancel_right,map_mul]
    have t := congrArg (fun t : SL3C => t.val i j) m
    simp only [SpecialLinearGroup.coe_mul,diag,diagonal_mul,mul_diagonal] at t
    exact mul_right_cancel₀ nz (t.trans (mul_comm _ _))
  choose j hj using act
  have key : Function.Injective j := by
    intro u v e
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    apply inj
    change a (u.val x) i = a (v.val x) i
    rw [hj,hj,e]
  have t := Nat.card_le_card_of_injective j key
  rw [Nat.card_fin,← Nat.card_congr (QuotientGroup.quotientKerEquivRange F).toEquiv] at t
  unfold F at t
  rw [normalizerMonoidHom_ker,← index,← relIndex] at t
  exact t

-- シロー5部分群では共役作用の位数は4の約数でもあるので2以下になる。
local instance sl3FiveActPrime : Fact (Nat.Prime 5) := ⟨by decide⟩
theorem sl3FiveActionBound (hp : sl3Primitive G) (d : 5 ∣ Nat.card G)
    (P : Sylow 5 G) :
    (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) ≤ 2 := by
  let H := P.toSubgroup
  let C := centralizer (P : Set G)
  let N := normalizer (P : Set G)
  have : IsCyclic H := sl3PrimeCyclic hp (by decide : 5 ≤ 5) H P.isPGroup
  have sub : H ≤ C := fun g hg => mem_centralizer_iff.mpr fun a ha =>
    congrArg Subtype.val (mul_comm' (⟨a,ha⟩ : H) ⟨g,hg⟩)
  have no : ¬ 5 ∣ C.relIndex N := fun t => P.not_dvd_index
    (t.trans ((relIndex_dvd_of_le_left N sub).trans (relIndex_dvd_index_of_le le_normalizer)))
  obtain ⟨k,hk⟩ := P.isPGroup.exists_card_eq
  have pos : 0 < k := by
    have e := P.dvd_card_of_dvd_card d
    by_contra! a
    rw [hk,show k = 0 by omega,pow_zero] at e; contradiction
  have key := Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective H.normalizerMonoidHom)
  rw [normalizerMonoidHom_ker,← index,← relIndex,IsCyclic.card_mulAut,
    show Nat.card H = 5^k from hk,Nat.totient_prime_pow (by decide : Nat.Prime 5) pos] at key
  have dv : C.relIndex N ∣ 4 :=
    (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr no).symm.pow_right (k-1)).dvd_of_dvd_mul_left key
  have h : C.relIndex N ≤ 3 := sl3PrimeActionBound P d
  change C.relIndex N ≤ 2
  by_contra! bad
  rw [show C.relIndex N = 3 by omega] at dv
  contradiction
end
