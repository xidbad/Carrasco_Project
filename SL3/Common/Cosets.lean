import SL3.Common.Extensions

/-! §§3.4–3.5. 生成元による剰余類の置換から群の位数を数える。 -/
open Subgroup
noncomputable section
variable {Γ : Type} [Group Γ]

-- 各剰余類代表に右から y を掛けた結果を、K の元と代表の積に書き直せることを表す。
def sl3Move (K : Subgroup Γ) (x z y : Γ) (p : ℕ) : Prop :=
  ∀ i < p, ∃ k ∈ K, ∃ j < p, z*x^i*y = k*(z*x^j)

-- 剰余類の遷移条件から全元の表示を導き、群の位数が K の位数の p+1 倍と分かる。
theorem sl3Cosets {K G : Subgroup Γ} [Finite K] {X : Set Γ} {x z : Γ}
    {p : ℕ} (hp : 0 < p) (hG : G = Subgroup.closure (insert z X))
    (sub : X ⊆ K) (le : K ≤ G) (hx : x ∈ K) (hz : z ∉ K) (zz : z^2 = 1)
    (step : ∀ y ∈ X, sl3Move K x z y p)
    (swap : ∀ i < p, 0 < i → ∃ k ∈ K, ∃ j < p, z*x^i*z = k*(z*x^j)) :
    Nat.card G = Nat.card K * (p+1) ∧
    ∀ g ∈ G, g ∈ K ∨ ∃ k ∈ K, ∃ i < p, g = k*(z*x^i) := by
  classical
  let R : Option (Fin p) → Γ := fun i => i.elim 1 (fun j => z*x^j.val)
  let f : K × Option (Fin p) → Γ := fun a => a.1.val * R a.2
  have outside (i : ℕ) : z*x^i ∉ K := fun h => hz ((K.mul_mem_cancel_right (K.pow_mem hx i)).mp h)
  have diff (i j : Fin p) (lt : j < i) (a b : K)
      (eq : a.val * (z*x^i.val) = b.val * (z*x^j.val)) : False := by
    have lt' : j.val < i.val := lt
    obtain ⟨k,hk,l,_,e⟩ := swap (i.val-j.val) (by omega) (by omega)
    have m : z*x^(i.val-j.val)*z ∈ K := by
      have u : z*x^(i.val-j.val)*z = a.val⁻¹*b.val := by
        rw [pow_sub x lt'.le,← mul_assoc]
        apply mul_left_cancel (a := a.val)
        rw [← mul_assoc,← mul_assoc,eq, mul_assoc b.val, mul_inv_cancel_right,
          mul_assoc,← sq,zz,mul_one,mul_inv_cancel_left]
      exact u.symm ▸ K.mul_mem (K.inv_mem a.property) b.property
    rw [e] at m
    exact outside l ((K.mul_mem_cancel_left hk).mp m)
  have inj : Function.Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    change a.val * R i = b.val * R j at eq
    have ij : i = j := by
      cases i <;> cases j
      · rfl
      · simp [R] at eq
        exact (outside _ ((K.mul_mem_cancel_left b.property).mp (eq ▸ a.property))).elim
      · simp [R] at eq
        exact (outside _ ((K.mul_mem_cancel_left a.property).mp (eq.symm ▸ b.property))).elim
      · rename_i i j
        rcases lt_trichotomy i j with h|h|h
        · exact (diff j i h b a eq.symm).elim
        · rw [h]
        · exact (diff i j h a b eq).elim
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel eq)) rfl
  have zm : z ∈ G := by rw [hG]; exact subset_closure (.inl rfl)
  have inG (a : K × Option (Fin p)) : f a ∈ G := by
    apply G.mul_mem (le a.1.property)
    cases a.2
    · exact G.one_mem
    · exact G.mul_mem zm (G.pow_mem (le hx) _)
  have move (y : Γ) (hy : y ∈ insert z X) (a : K × Option (Fin p)) :
      f a * y ∈ Set.range f := by
    obtain ⟨a,_|i⟩ := a
    · simp only [f,R,Option.elim_none,mul_one]
      rcases hy with rfl|hy
      · exact ⟨(a,some ⟨0,hp⟩),by simp⟩
      exact ⟨(⟨_,K.mul_mem a.property (sub hy)⟩,none),by simp⟩
    · change a.val * (z*x^i.val) * y ∈ _
      rw [mul_assoc]
      by_cases zero : y = z ∧ i.val = 0
      · exact ⟨(a,none),by simp [f,R,zero.1,zero.2,← sq,zz]⟩
      have m : ∃ k ∈ K, ∃ j < p, z*x^i.val*y = k*(z*x^j) := by
        rcases hy with rfl|hy
        · exact swap _ i.isLt (Nat.pos_of_ne_zero (fun h => zero ⟨rfl,h⟩))
        exact step _ hy _ i.isLt
      obtain ⟨k,hk,j,hj,e⟩ := m
      exact ⟨(⟨_,K.mul_mem a.property hk⟩,some ⟨j,hj⟩),by simp [f,R,e,mul_assoc]⟩
  have sur (g : Γ) (hg : g ∈ G) : g ∈ Set.range f := by
    rw [hG] at hg
    induction hg using Subgroup.closure_induction_right with
    | one => exact ⟨(1,none),by simp [f,R]⟩
    | mul_right _ _ y hy ih => obtain ⟨a,rfl⟩ := ih; exact move y hy a
    | mul_inv_cancel _ _ y hy ih =>
      obtain ⟨a,rfl⟩ := ih
      choose u hu using move y hy
      have ui : Function.Injective u := by
        intro i j e
        exact inj (mul_right_cancel ((hu i).symm.trans ((congrArg f e).trans (hu j))))
      obtain ⟨b,hb⟩ := Finite.surjective_of_injective ui a
      exact ⟨b,by rw [← hb,hu,mul_inv_cancel_right]⟩
  constructor
  · let e : K × Option (Fin p) ≃ G := Equiv.ofBijective (fun a => ⟨f a,inG a⟩)
      ⟨fun _ _ h => inj (congrArg Subtype.val h),fun g => by
        obtain ⟨a,h⟩ := sur _ g.property
        exact ⟨a,Subtype.ext h⟩⟩
    rw [← Nat.card_congr e,Nat.card_prod,Nat.card_eq_fintype_card (α := Option (Fin p))]
    simp
  intro g hg
  obtain ⟨⟨k,_|i⟩,rfl⟩ := sur g hg
  · left; simp [f,R]
  exact .inr ⟨_,k.property,_,i.isLt,rfl⟩

end
