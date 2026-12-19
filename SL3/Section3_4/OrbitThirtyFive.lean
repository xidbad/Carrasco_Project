import SL3.Section3_4.PrimeDensity

/-! 36点上の置換の符号を使って位数35の元を排除する。 -/
open Subgroup MulAction
noncomputable section

-- 1点を除く35点で正則に作用する巡回群を反転し、さらに1点を固定する元は奇置換になる。
theorem sl3OddOrbit {A X : Type} [Group A] [Group.IsPerfect A] [Finite X] [MulAction A X]
    (n : Nat.card X = 36) (L : Subgroup A) (c : Nat.card L = 35)
    (P Q : X) (ne : Q ≠ P) (fixed : ∀ w ∈ L, w • P = P)
    (free : ∀ w ∈ L, w • Q = Q → w = 1) :
    ¬ ∃ t : A, t • P = P ∧ ∀ w ∈ L, t*w*t⁻¹ = w⁻¹ := by
  classical
  rintro ⟨t,hp,rev⟩
  let f (x : L) := x.val • Q
  have inj : Function.Injective f := by
    intro a b h
    have e := free (b.val⁻¹*a.val) (L.mul_mem (L.inv_mem b.property) a.property)
      (by rw [mul_smul,show a.val • Q = b.val • Q from h,inv_smul_smul])
    exact Subtype.ext (inv_mul_eq_one.mp e).symm
  have eq : Set.range f = ({P} : Set X)ᶜ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨x,rfl⟩ h
      exact ne (smul_left_cancel x.val ((show x.val • Q = P from h).trans (fixed _ x.property).symm))
    rw [Set.ncard_compl,Set.ncard_singleton,n,Set.ncard_range_of_injective inj,c]
  obtain ⟨u,hu⟩ := show t • Q ∈ Set.range f by
    rw [eq]
    exact fun h => ne (smul_left_cancel t ((show t • Q = P from h).trans hp.symm))
  let s := u.val⁻¹*t
  have sp : s • P = P := by unfold s; rw [mul_smul,hp,fixed _ (L.inv_mem u.property)]
  have sq : s • Q = Q := by unfold s; rw [mul_smul,← hu]; unfold f; rw [inv_smul_smul]
  have ab (x : L) : u*x = x*u := by
    apply Subtype.ext
    have h := rev _ (L.mul_mem u.property x.property)
    rw [show t*(u.val*x.val)*t⁻¹ = (t*u.val*t⁻¹)*(t*x.val*t⁻¹) by group,
      rev _ u.property,rev _ x.property,mul_inv_rev] at h
    exact inv_injective (by change (u.val*x.val)⁻¹ = (x.val*u.val)⁻¹; rw [mul_inv_rev,mul_inv_rev,h])
  have move (x : L) : s • f x = f x⁻¹ := by
    have v : s*x.val = x.val⁻¹*s := by
      unfold s
      rw [mul_assoc,mul_inv_eq_iff_eq_mul.mp (rev _ x.property),← mul_assoc,
        show u.val⁻¹*x.val⁻¹ = x.val⁻¹*u.val⁻¹ by
          simpa using congrArg (fun a : L => a.val⁻¹) (ab x).symm,mul_assoc]
    unfold f
    rw [← mul_smul,v,mul_smul,sq]; rfl
  let := Fintype.ofFinite X
  let F := MulAction.toPermHom A X
  have fs : F s ^ 2 = 1 := by
    rw [pow_two]
    apply Equiv.ext
    intro R
    change s • s • R = R
    by_cases h : R = P
    · rw [h,sp,sp]
    obtain ⟨x,rfl⟩ := (show R ∈ Set.range f by rw [eq]; exact h)
    rw [move,move,inv_inv]
  have pts : Function.fixedPoints (F s) = ({Q,P} : Set X) := by
    ext R
    change s • R = R ↔ R = Q ∨ R = P
    constructor
    · intro h
      by_cases r : R = P
      · exact .inr r
      obtain ⟨x,rfl⟩ := (show R ∈ Set.range f by rw [eq]; exact r)
      have e := inj ((move x).symm.trans h)
      have a : orderOf x ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr
        (by rw [pow_two,← inv_eq_iff_mul_eq_one]; exact e)
      have b := orderOf_dvd_natCard x
      rw [c] at b
      have one := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 2 35) a b)
      left; rw [one]; exact one_smul A Q
    rintro (rfl|rfl)
    · exact sq
    exact sp
  have h : Equiv.Perm.sign (F s) = 1 := Group.Abelianization.commutator_le_ker
    (Equiv.Perm.sign.comp F) Group.IsPerfect.mem_commutator
  have count : Nat.card (Function.fixedPoints (F s)) = 2 := by
    rw [Nat.card_coe_set_eq,pts,Set.ncard_pair ne]
  rw [Equiv.Perm.sign_of_pow_two_eq_one fs,← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card,n,count] at h
  exact (by decide : (-1 : ℤˣ)^((36-2)/2 : ℕ) ≠ 1) h

local instance sl3OrbitFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance sl3OrbitSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
variable {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]

-- 転送と共役作用の上界により、シロー5部分群の正規化群の各元の平方は中心化群に入る。
theorem sl3FiveNormalizerSquare (hp : sl3Primitive G) (d : 5 ∣ Nat.card G)
    (P : Sylow 5 G) {t : G} (h : t ∈ normalizer (P : Set G)) :
    t^2 ∈ centralizer (P : Set G) := by
  let H := P.toSubgroup
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  have : IsCyclic H := sl3PrimeCyclic hp (by decide : 5 ≤ 5) H P.isPGroup
  have lo : C.relIndex N ≠ 1 := fun e => sl3NoncentralSylow P d (relIndex_eq_one.mp e)
  have hi : C.relIndex N ≤ 2 := sl3FiveActionBound hp d P
  have pos : 0 < C.relIndex N := (C.subgroupOf N).index_pos
  have eq : C.relIndex N = 2 := by omega
  let K := H.normalizerMonoidHom.ker
  have card : Nat.card (N ⧸ K) = 2 := by
    rw [← index]
    unfold K
    rw [normalizerMonoidHom_ker]
    exact eq
  let y : N := ⟨t,h⟩
  have m : y^2 ∈ K := (QuotientGroup.eq_one_iff _).mp (by
    rw [QuotientGroup.mk_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((_root_.orderOf_dvd_natCard ((QuotientGroup.mk' K) y)).trans card.dvd))
  unfold K at m
  rw [normalizerMonoidHom_ker] at m
  exact m

-- 35乗が1の非単位元の中心化群は可換である。
omit [Group.IsPerfect G] in
theorem sl3Commute35 (r : sl3RegularPrime G 5) (s : sl3RegularPrime G 7)
    {w a b : G} (pow : w^35 = 1) (ne : w ≠ 1) (u : Commute a w) (v : Commute b w) :
    Commute a b := by
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp ne)
  have h : p ∣ 5*7 := d.trans (orderOf_dvd_iff_pow_eq_one.mpr pow)
  have o := orderOf_pow_orderOf_div (orderOf_pos w).ne' d
  rcases pr.dvd_mul.mp h with t|t
  · have e := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp t |>.resolve_left pr.ne_one
    subst p
    exact r o (u.pow_right _) (v.pow_right _)
  have e := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp t |>.resolve_left pr.ne_one
  subst p
  exact s o (u.pow_right _) (v.pow_right _)

-- シロー5部分群が36個なら、位数35の元は他の35個を巡回させる。
-- 正規化群のうち中心化群に入らない元はこの巡回群を反転するので、置換の符号と矛盾する。
set_option maxHeartbeats 700000 in
theorem sl3No35At36 (hp : sl3Primitive G) (n : Nat.card (Sylow 5 G) = 36)
    (g : G) (o : orderOf g = 35) : False := by
  have d : 5 ∣ Nat.card G := (by decide : 5 ∣ 35).trans (o.symm.dvd.trans (orderOf_dvd_natCard g))
  have r : sl3RegularPrime G 5 := sl3RegularOfDistinct (by decide) (sl3Theorem38Five hp)
  have s : sl3RegularPrime G 7 := sl3RegularOfDistinct (by decide) (sl3Theorem38Seven hp)
  let x := g^7
  have ox : orderOf x = 5 := by unfold x; rw [orderOf_pow' _ (by decide : 7 ≠ 0),o]; decide
  obtain ⟨P,l⟩ := (IsPGroup.of_card (show Nat.card (zpowers x) = 5^1 from
    (Nat.card_zpowers _).trans ox)).exists_le_sylow
  have mx : x ∈ P := l (mem_zpowers _)
  let C := centralizer (P : Set G)
  let N := normalizer (P : Set G)
  let L := zpowers g
  have card : Nat.card L = 35 := (Nat.card_zpowers _).trans o
  have le : L ≤ C := zpowers_le.mpr (sl3CentralOfRegular r P mx ox ((Commute.refl g).pow_right 7))
  have ab (a b : G) (ha : a ∈ C) (hb : b ∈ C) : Commute a b :=
    r ox (Commute.symm (mem_centralizer_iff.mp ha _ mx)) (Commute.symm (mem_centralizer_iff.mp hb _ mx))
  have pow (w : G) (m : w ∈ L) : w^35 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((L.orderOf_dvd_natCard m).trans card.dvd)
  have : Nontrivial (Sylow 5 G) := Finite.one_lt_card_iff_nontrivial.mp (by rw [n]; decide)
  obtain ⟨Q,ne⟩ := exists_ne P
  have fixed (w : G) (m : w ∈ L) : w • P = P :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (centralizer_le_normalizer _ (le m))
  have free (w : G) (m : w ∈ L) (h : w • Q = Q) : w = 1 := by
    by_contra nw
    have k := sl3FiveNormalizerSquare hp d Q (Sylow.smul_eq_iff_mem_normalizer.mp h)
    have u : w ∈ centralizer (Q : Set G) := by
      have v := (centralizer (Q : Set G)).pow_mem k 18
      rwa [← pow_mul,show 2*18 = 35+1 by decide,pow_succ,pow w m,one_mul] at v
    have ix : x ∈ Q := sl3RegularInside Q ox (mem_centralizer_iff.mpr fun a ha =>
      (sl3Commute35 r s (pow w m) nw (mem_centralizer_iff.mp u _ ha)
        (mem_centralizer_iff.mp (le m) _ mx)).eq)
    exact ne (sl3RegularIntersection r Q P ix mx (fun e => by rw [e,orderOf_one] at ox; contradiction))
  have := sl3PrimeCyclic hp (by decide : 5 ≤ 5) P.toSubgroup P.isPGroup
  obtain ⟨t,mt,nt⟩ := Set.not_subset.mp (show ¬ (N : Set G) ⊆ C from sl3NoncentralSylow P d)
  apply sl3OddOrbit n L card P Q ne fixed free
  refine ⟨t,Sylow.smul_eq_iff_mem_normalizer.mpr mt,?_⟩
  intro w mw
  let f := MulAut.conj t
  have fc : f w ∈ C := by
    apply mem_centralizer_iff.mpr
    intro a ha
    have b := (mem_normalizer_iff.mp (N.inv_mem mt) a).mp ha
    rw [inv_inv] at b
    have h := congrArg f (mem_centralizer_iff.mp (le mw) _ b)
    rw [map_mul _ _ w,map_mul _ w _,show f (t⁻¹*a*t) = a by unfold f; simp [MulAut.conj_apply,mul_assoc]] at h
    exact h
  have ff : f (f w) = w := by
    change t*(t*w*t⁻¹)*t⁻¹ = w
    rw [show t*(t*w*t⁻¹)*t⁻¹ = (t^2)*w*(t^2)⁻¹ by simp [pow_two,mul_assoc],
      (ab _ _ (sl3FiveNormalizerSquare hp d P mt) (le mw)).eq,mul_inv_cancel_right]
  have cw := ab _ _ fc (le mw)
  have pw : (f w*w)^35 = 1 := by rw [cw.mul_pow,← map_pow,pow w mw,map_one,one_mul]
  have ct : Commute t (f w*w) := by
    have u : f (f w*w) = f w*w := by rw [map_mul,ff,cw.eq]
    exact mul_inv_eq_iff_eq_mul.mp (show t*(f w*w)*t⁻¹ = f w*w from u)
  change f w = w⁻¹
  apply eq_inv_iff_mul_eq_one.mpr
  by_contra bad
  exact nt (sl3CentralOfRegular r P mx ox (sl3Commute35 r s pw bad ct
    (mem_centralizer_iff.mp (C.mul_mem fc (le mw)) _ mx)))
end
