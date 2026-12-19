import SL3.Section3_4.EightPoints

/-! §3.4.2　8点上の共通の置換模型と、位数168の単純群の同型。 -/
open Equiv Subgroup
noncomputable section
local instance sl3Order168Seven : Fact (Nat.Prime 7) := ⟨by decide⟩

def sl3Model8 := sl3Triple sl3X8 sl3Y8 sl3Z8

set_option maxHeartbeats 1600000 in
theorem sl3Model8Card : Nat.card sl3Model8 = 168 := by
  have ne : sl3Y8 * sl3X8 ≠ sl3X8 * sl3Y8 := by decide
  have out : sl3Z8 ∉ sl3Pair sl3X8 sl3Y8 :=
    sl3OutsidePair (p:=7) (q:=3) (a:=2) (by decide) (by decide) (by decide) ne (by decide)
  exact sl3ISize (x:=sl3X8) (y:=sl3Y8) (z:=sl3Z8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ne out

theorem sl3EightFlip {b : SL3P8} (rel : b * sl3Y8 = sl3Y8^2 * b)
    (free : ∀ i, b i ≠ i) : b 7 = 0 ∧ b 0 = 7 ∧ ∃ k : Fin 3, (sl3Y8^k.val) (b 1) = 3 := by
  have t (i : Fin 8) : b (sl3Y8 i) = (sl3Y8^2) (b i) := DFunLike.congr_fun rel i
  have u : b 7 = 0 := (by decide : ∀ i : Fin 8, i ≠ 7 → i = (sl3Y8^2) i → i = 0) _ (free 7) (t 7)
  have v : b 0 = 7 := (by decide : ∀ i : Fin 8, i ≠ 0 → i = (sl3Y8^2) i → i = 7) _ (free 0) (t 0)
  refine ⟨u,v,?_⟩
  have m : b 1 ≠ 0 := by rw [← u]; exact b.injective.ne (by decide)
  have n : b 1 ≠ 7 := by rw [← v]; exact b.injective.ne (by decide)
  have j : b 2 = (sl3Y8^2) (b 1) := t 1
  have l : b 4 = (sl3Y8^2) (b 2) := t 2
  have tab : ∀ i : Fin 8, i ≠ 0 → i ≠ 7 → i ≠ 1 → (sl3Y8^2) i ≠ 2 →
      (sl3Y8^2) ((sl3Y8^2) i) ≠ 4 → ∃ k : Fin 3, (sl3Y8^k.val) i = 3 := by decide
  exact tab _ m n (free 1) (j ▸ free 2) (by rw [← j,← l]; exact free 4)

theorem sl3EightZ {b : SL3P8} (rel : b * sl3Y8 = sl3Y8^2 * b)
    (sqb : b^2 = 1) (u : b 7 = 0) (h : b 1 = 3) : b = sl3Z8 := by
  have t (i : Fin 8) : b (sl3Y8 i) = (sl3Y8^2) (b i) := DFunLike.congr_fun rel i
  have j (i : Fin 8) : b (b i) = i := DFunLike.congr_fun (show b*b = 1 by rw [← sq,sqb]) i
  have v : b 0 = 7 := by rw [← u,j]
  have w : b 3 = 1 := by rw [← h,j]
  have m : b 2 = 5 := (t 1).trans (by rw [h]; decide)
  have n : b 4 = 6 := (t 2).trans (by rw [m]; decide)
  have p : b 5 = 2 := by rw [← m,j]
  have q : b 6 = 4 := by rw [← n,j]
  apply Equiv.ext; intro i
  fin_cases i <;> first | exact v | exact h | exact m | exact w | exact n | exact p | exact q | exact u

variable {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]

omit [IsSimpleGroup Γ] in
theorem sl3Order168Flip (c : Nat.card Γ = 168) (f : Γ →* SL3P8) (inj : Function.Injective f)
    (fix : ∀ a : Γ, ∀ i : Fin 8, f a i = i → a^21 = 1) (ym : sl3Y8 ∈ f.range) :
    sl3Z8 ∈ f.range := by
  obtain ⟨y,hy⟩ := ym
  have o : orderOf y = 3 := by rw [← orderOf_injective f inj,hy,sl3Y8ord]
  obtain ⟨a,i,hi,ne,e⟩ := sl3SylowPower o (by rw [c]; decide)
  have nz : i ≠ 0 := by
    intro h
    rw [h,pow_zero] at e
    have t : y = 1 := (MulAut.conj a).injective (e.trans (map_one _).symm)
    rw [t,orderOf_one] at o; contradiction
  have two : i = 2 := by omega
  subst i
  have flip (d : Γ) (eq : d*y*d⁻¹ = y^2) :
      f d * sl3Y8 = sl3Y8^2 * f d ∧ ∀ j, f d j ≠ j := by
    constructor
    · simpa only [map_mul,map_pow,hy] using congrArg f (mul_inv_eq_iff_eq_mul.mp eq)
    · intro j h
      have v := sl3IteratePower eq 21
      rw [fix d j h,one_mul,inv_one,mul_one,← pow_mod_orderOf,o,show 2^21%3=2 by decide,sq] at v
      have t : y = 1 := mul_left_cancel (v.symm.trans (mul_one y).symm)
      rw [t,orderOf_one] at o; contradiction
  obtain ⟨u,v,_⟩ := sl3EightFlip (flip a e).1 (flip a e).2
  have sqb : (a^21)^2 = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact fix _ 7 (by rw [sq,map_mul,Perm.mul_apply,u,v])
  have rel : a^21*y*(a^21)⁻¹ = y^2 := by
    rw [sl3IteratePower e,← pow_mod_orderOf,o,show 2^21%3=2 by decide]
  obtain ⟨r,s⟩ := flip _ rel
  obtain ⟨l,_,k,hk⟩ := sl3EightFlip r s
  have ry : a^21*y^k.val = (y^2)^k.val*a^21 :=
    (show SemiconjBy (a^21) y (y^2) from mul_inv_eq_iff_eq_mul.mp rel).pow_right k.val
  refine ⟨y^k.val*a^21,sl3EightZ ?_ ?_ ?_ ?_⟩
  · rw [map_mul,map_pow,hy,mul_assoc,r,← mul_assoc,← mul_assoc,
      ((Commute.refl sl3Y8).pow_pow k.val 2).eq]
  · rw [← map_pow,sq,mul_assoc,← mul_assoc (a^21),ry,mul_assoc _ (a^21),
      ← sq,sqb,mul_one,← pow_mul,← pow_add,show k.val+2*k.val = 3*k.val by omega,
      pow_mul,show y^3=1 from orderOf_dvd_iff_pow_eq_one.mp o.dvd,one_pow,map_one]
  · rw [map_mul,map_pow,hy,Perm.mul_apply,l]
    exact (by decide : ∀ j : Fin 3, (sl3Y8^j.val) 0 = 0) k
  · rw [map_mul,map_pow,hy,Perm.mul_apply,hk]

theorem sl3Order168Model (c : Nat.card Γ = 168) : Nonempty (Γ ≃* sl3Model8) := by
  obtain ⟨f,inj,x,fix⟩ := sl3Order168Action c
  have y := sl3Order168Normal c f inj fix x
  have z := sl3Order168Flip c f inj fix y
  have eq : sl3Model8 = f.range := by
    apply Subgroup.eq_of_le_of_card_ge
    · apply (Subgroup.closure_le _).mpr
      simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
      exact ⟨x,y,z⟩
    · rw [← Subgroup.map_top,Subgroup.card_map_of_injective inj,card_top,c,sl3Model8Card]
  exact ⟨(MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr eq.symm)⟩

end
