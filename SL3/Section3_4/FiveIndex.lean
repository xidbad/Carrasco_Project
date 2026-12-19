import SL3.Section3_4.FiveRank
import SL3.Section3_4.SmallSimple

/-! 位数5の場合の別証明。定理39の代わりに、定理35、36から得た素因数の
制限と、二項二十面体群の持ち上げを含む真部分群の指数を使う。 -/
open Subgroup Matrix
noncomputable section

theorem sl3Exclude600 {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    (H : Subgroup Γ) (nt : H ≠ ⊤) (large : 600 ∣ Nat.card H)
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card Γ → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card Γ) (three : ¬ 27 ∣ Nat.card Γ)
    (five : ¬ 125 ∣ Nat.card Γ) (seven : ¬ 49 ∣ Nat.card Γ)
    (alt : (¬ 9 ∣ Nat.card Γ) ∨ (¬ 35 ∣ Nat.card Γ)) : False := by
  have dvd : H.index * 600 ∣ Nat.card Γ := by
    rw [← H.index_mul_card]; exact Nat.mul_dvd_mul_left _ large
  have cos := Subgroup.card_dvd_of_injective _ (sl3CosetInjective H nt)
  rw [Nat.card_perm,← index_eq_card] at cos
  have small : 6 < H.index := by
    by_contra! h
    have t := (large.trans H.card_subgroup_dvd_card).trans
      (cos.trans (Nat.factorial_dvd_factorial h))
    exact (by decide : ¬ 600 ∣ Nat.factorial 6) t
  have split (p : ℕ) (a : p ∣ H.index) : p*600 ∣ Nat.card Γ :=
    (Nat.mul_dvd_mul a (dvd_refl 600)).trans dvd
  have primes (p : ℕ) (hp : p.Prime) (a : p ∣ H.index) : p = 3 ∨ p = 7 := by
    have u := bound p hp (a.trans H.index_dvd_card)
    have t := split p a
    interval_cases p <;> first
      | decide
      | exact ((by decide : ¬ Nat.Prime _) hp).elim
      | exact (two ((by decide : 16 ∣ 2*600).trans t)).elim
      | exact (five ((by decide : 125 ∣ 5*600).trans t)).elim
  obtain ⟨p,hp,a⟩ := Nat.exists_prime_and_dvd (show H.index ≠ 1 by omega)
  have div (q : ℕ) (ex : ∀ r : ℕ, r.Prime → r ∣ H.index → r = q)
      (no : ¬ q*q ∣ H.index) : H.index = q := by
    have e := ex p hp a
    subst p
    obtain ⟨k,hk⟩ := a
    by_cases h : k = 1
    · rw [hk,h,mul_one]
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd h
    have eq := ex r hr (dr.trans (by rw [hk]; exact dvd_mul_left _ _))
    subst r
    exact (no (by rw [hk]; exact Nat.mul_dvd_mul_left q dr)).elim
  rcases alt with n|n
  · have u : H.index = 7 := div 7 (fun r hr dr =>
      (primes r hr dr).resolve_left (by
        intro e; subst r; exact n ((by decide : 9 ∣ 3*600).trans (split 3 dr))))
      (fun a => seven (a.trans H.index_dvd_card))
    rw [u] at dvd cos
    exact (by decide : ¬ 7*600 ∣ Nat.factorial 7) (dvd.trans cos)
  · have u : H.index = 3 := div 3 (fun r hr dr =>
      (primes r hr dr).resolve_right (by
        intro e; subst r; exact n ((by decide : 35 ∣ 7*600).trans (split 7 dr))))
      (fun a => three ((by decide : 27 ∣ 9*600).trans (split 9 a)))
    omega

theorem sl3BlockImage {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G)
    {Γ : Type} [Group Γ] (q : G →* Γ) (ker : q.ker ≤ sl3Scalars G)
    (b : sl3LargeBlock G) : ∃ H : Subgroup Γ, H ≠ ⊤ ∧ 600 ∣ Nat.card H := by
  obtain ⟨L,le,⟨W,hb,ht,s⟩,d,z⟩ := b
  let K := L.subgroupOf G
  let f := q.comp K.subtype
  have inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply bot_unique
    intro x hx
    exact Subtype.ext (Subtype.ext (z x.val.val x.property (ker (show x.val ∈ q.ker from hx))))
  refine ⟨f.range,?_,?_⟩
  · intro top
    apply hp.1
    refine ⟨W,hb,ht,?_⟩
    intro g hg v hv
    let u : G := ⟨g,hg⟩
    obtain ⟨x,hx⟩ := MonoidHom.range_eq_top.mp top (q u)
    change q x.val = q u at hx
    have m : u*x.val⁻¹ ∈ q.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,hx,mul_inv_cancel]
    obtain ⟨i,_,e⟩ := (sl3Example45 _).mp (ker m)
    have r : (u*x.val⁻¹).val * x.val.val = g := congrArg Subtype.val (inv_mul_cancel_right u x.val)
    change Matrix.scalar (Fin 3) (sl3Omega^i) = (u*x.val⁻¹).val.val at e
    rw [← r,SpecialLinearGroup.coe_mul,← mulVec_mulVec,← e]
    have diag (w : Vec3C) : scalar (Fin 3) (sl3Omega^i) *ᵥ w = sl3Omega^i • w := by
      ext j; simp [scalar,mulVec_diagonal]
    rw [diag]
    exact W.smul_mem _ (s x.val.val x.property v hv)
  · rw [← Subgroup.map_top,card_map_of_injective inj,card_top,
      Nat.card_congr (subgroupOfEquivOfLe le).toEquiv]
    exact d

theorem sl3Theorem38OfBounds {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G)
    {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    (q : G →* Γ) (ker : q.ker ≤ sl3Scalars G) (div : Nat.card Γ ∣ Nat.card G)
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card Γ) (three : ¬ 27 ∣ Nat.card Γ)
    (no25 : ¬ sl3HasOrder G 25) (no49 : ¬ sl3HasOrder G 49)
    (alt : (¬ 9 ∣ Nat.card Γ) ∨ (¬ 35 ∣ Nat.card Γ))
    (p : ℕ) (m : p ∈ ({5,7} : Set ℕ)) : ¬ sl3TwoMultipliers G p := by
  intro t
  obtain ⟨_,b,_⟩ := sl3RepeatedPair hp (by simpa using m) t
  obtain ⟨H,n,d⟩ := sl3BlockImage hp q ker b
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have seven : ¬ 49 ∣ Nat.card G := fun a => sl3Theorem38Seven hp
    (sl3SquareLarge (p:=7) a no49)
  exact sl3Exclude600 H n d (fun r hr dr => bound r hr (dr.trans div)) two three
    (fun e => sl3No125 no25 (e.trans div)) (fun e => seven (e.trans div)) alt

end
