import SL3.Section3_5.ValentinerOrbit
import SL3.Section3_6.ValentinerPerfect

/-! §3.5.3　位数360の単純商を持つ完全群を (L) に共役で移す。 -/
open Matrix Subgroup
noncomputable section
namespace SL3Val

variable {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]
  [IsSimpleGroup (G ⧸ sl3Scalars G)]

theorem expFour {P : SL3C} {x : SL3C} (hx : x ∈ sl3Conjugate G P) (h : x^8 = 1) :
    x^4 = 1 := by
  obtain ⟨g,hg,rfl⟩ := hx
  let f := (MulAut.conj P).toMonoidHom
  have inj : Function.Injective f := (MulAut.conj P).injective
  change f g ^ 8 = 1 at h
  rw [← map_pow] at h
  have p : g^8 = 1 := inj (h.trans (map_one f).symm)
  have t : g^4 = 1 := sl3CentralTwoPower (SL3Reduction.eight (⟨g,hg⟩ : G) (Subtype.ext p))
  change f g ^ 4 = 1
  rw [← map_pow,t,map_one]

theorem noFour {P : SL3C} : ¬ sl3SpecialFour (sl3Conjugate G P) := by
  rintro ⟨_,⟨g,hg,rfl⟩,Q,e⟩
  change (Q*(P*g*P⁻¹)*Q⁻¹).val = _ at e
  rw [show Q*(P*g*P⁻¹)*Q⁻¹ = Q*P*g*(Q*P)⁻¹ by group] at e
  have t := sl3CentralTwoPower ((sl3TwoInputs G).thm36Four g hg _ e)
  have k : (Q*P*g*(Q*P)⁻¹)^2 = 1 := by
    change (MulAut.conj (Q*P) g)^2 = 1
    rw [← map_pow,t,map_one]
  have u := congrArg (fun a : SL3C => a.val 0 0) k
  simp only [SpecialLinearGroup.coe_pow,e,diagonal_pow,diagonal_apply_eq,Pi.pow_apply,
    SpecialLinearGroup.coe_one,one_apply_eq] at u
  change Complex.I^2 = 1 at u
  rw [Complex.I_sq] at u
  norm_num at u

theorem notComm {P : SL3C} (le : sl3E ≤ sl3Conjugate G P)
    {x : SL3C} (hx : x ∈ sl3Conjugate G P) (ne : x ∉ sl3E)
    (s : x^2 ∈ zpowers sl3V) (n : x ∈ normalizer (zpowers sl3V : Set SL3C)) :
    ¬ Commute x sl3V := by
  intro c
  let K := zpowers sl3V ⊔ zpowers x
  have v : zpowers sl3V ≤ sl3E := zpowers_le.mpr sl3V_mem
  have sub : K ≤ sl3Conjugate G P := sup_le (v.trans le) (zpowers_le.mpr hx)
  obtain ⟨d,_,repr⟩ := sl3Extension (G:=K) rfl n s (fun h => ne (v h))
  rw [Nat.card_zpowers,sl3VOrder] at d
  have := sl3FiniteCard d (by decide)
  have comm (g : SL3C) (hg : g ∈ K) (y : SL3C) (hy : y ∈ K) : g*y = y*g := by
    obtain ⟨i,_,_,⟨a,rfl⟩,rfl⟩ := repr g hg
    obtain ⟨j,_,_,⟨b,rfl⟩,rfl⟩ := repr y hy
    exact (((Commute.refl sl3V).zpow_left a |>.zpow_right b).mul_right
      ((c.symm.zpow_left a).pow_right j) |>.mul_left
      (((c.pow_left i).zpow_right b).mul_right ((Commute.refl x).pow_left i |>.pow_right j))).eq
  have exp (g : SL3C) (hg : g ∈ K) : g^4 = 1 :=
    expFour (sub hg) (orderOf_dvd_iff_pow_eq_one.mp ((K.orderOf_dvd_natCard hg).trans d.dvd))
  obtain ⟨g,hg,Q,e⟩ := sl3FourDiagonal d comm exp
  exact noFour (G := G) (P := P) ⟨g,sub hg,Q,e⟩

theorem reach (card : Nat.card G = 1080) (size : Nat.card (G ⧸ sl3Scalars G) = 360)
    {P : SL3C} (le : sl3E ≤ sl3Conjugate G P) : Reach G 1 (Real.sqrt 5) (-1) := by
  obtain ⟨x,hx,ne,s,n⟩ := sl3ValentinerTwo le
    ((card_map_of_injective (MulAut.conj P).injective).trans card)
  have f : IsOfFinOrder sl3V := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨4,by decide,orderOf_dvd_iff_pow_eq_one.mp sl3VOrder.dvd⟩
  have p : sl3V^4 = 1 := orderOf_dvd_iff_pow_eq_one.mp sl3VOrder.dvd
  have o : orderOf (x*sl3V*x⁻¹) = 4 :=
    (orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective sl3V).trans sl3VOrder
  have m := (mem_normalizer_iff.mp n _).mp (mem_zpowers sl3V)
  have t : x^4 = 1 := expFour hx (by
    have h := (zpowers sl3V).orderOf_dvd_natCard s
    rw [Nat.card_zpowers,sl3VOrder] at h
    exact (pow_mul x 2 4).trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have nc := notComm le hx ne s n
  rw [f.mem_zpowers_iff_mem_range_orderOf,sl3VOrder,Finset.mem_image] at m s
  obtain ⟨i,hi,e⟩ := m
  obtain ⟨j,hj,u⟩ := s
  rw [Finset.mem_range] at hi hj
  have inv : x*sl3V = sl3MinusSwap*sl3V*x := by
    rw [← sl3V_sq,← pow_succ]
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← e]
    interval_cases i
    · rw [← e,pow_zero,orderOf_one] at o; contradiction
    · rw [pow_one] at e
      exact (nc (mul_inv_eq_iff_eq_mul.mp e.symm)).elim
    · have bad := orderOf_dvd_iff_pow_eq_one.mpr
        (show (x*sl3V*x⁻¹)^2 = 1 by rw [← e,← pow_mul]; exact p)
      rw [o] at bad; contradiction
    · rfl
  apply canonical card size le hx ne (sl3ValentinerSwap n) inv
  have d : 4 ∣ j*2 := by
    rw [← sl3VOrder,orderOf_dvd_iff_pow_eq_one,pow_mul,u,← pow_mul]
    exact t
  rw [← u]
  interval_cases j
  · exact .inl (pow_zero _)
  · exact (by decide : ¬ 4 ∣ 1*2) d |>.elim
  · exact .inr sl3V_sq
  · exact (by decide : ¬ 4 ∣ 3*2) d |>.elim

theorem unique (card : Nat.card G = 1080) (size : Nat.card (G ⧸ sl3Scalars G) = 360)
    {P : SL3C} (le : sl3E ≤ sl3Conjugate G P) : ∃ Q, sl3Conjugate G Q = sl3L := by
  obtain ⟨U,a,x,hx,n,e⟩ := reach card size le
  have := sl3FiniteCard sl3L_card (by decide)
  have := sl3LPerfect
  have := sl3LQuotient_simple
  obtain ⟨V,v⟩ := sl3LEmbedsE
  have z : sl3Center ≤ sl3L := (show sl3Center ≤ sl3J from le_sup_right).trans sl3J_le_L
  have c := sl3CentralOrder sl3L z
  rw [sl3L_card] at c
  change 1080 = 3 * Nat.card (sl3L ⧸ sl3Scalars sl3L) at c
  have d : Nat.card (sl3L ⧸ sl3Scalars sl3L) = 360 := by omega
  obtain ⟨W,b,y,hy,_,f⟩ := reach sl3L_card d v
  have eq : x = y := Subtype.ext (e.trans f.symm)
  exact sl3ValentinerMatch card a b ⟨x,hx,eq.symm ▸ hy,n⟩

end SL3Val

theorem sl3Central360 {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]
    [IsSimpleGroup (G ⧸ sl3Scalars G)] (z : sl3Center ≤ G)
    (size : Nat.card (G ⧸ sl3Scalars G) = 360) (P : SL3C) (le : sl3E ≤ sl3Conjugate G P) :
    ∃ Q, sl3Conjugate G P = sl3Conjugate sl3L Q := by
  have card : Nat.card G = 1080 := (sl3CentralOrder G z).trans (by rw [size])
  obtain ⟨R,e⟩ := SL3Val.unique card size le
  exact ⟨P*R⁻¹,by rw [← e,sl3Conjugate_mul,inv_mul_cancel_right]⟩

end
