import Mathlib.RepresentationTheory.Character
import SL3.Common.BasisChange

/-! §3.4　同型を同時共役に引き上げるための補題。 -/
open Matrix Module Representation
noncomputable section

def sl3Rep {Γ : Type} [Group Γ] (f : Γ →* SL3C) : Representation ℂ Γ Vec3C where
  toFun x := (f x).val.toLin'
  map_one' := by simp; rfl
  map_mul' a b := by rw [map_mul,SpecialLinearGroup.coe_mul,toLin'_mul]; rfl

theorem sl3MatchingTrace {G H : Subgroup SL3C} [Finite G] (irr : ¬ sl3Reducible G)
    (e : G ≃* H) (t : ∀ x : G, x.val.val.trace = (e x).val.val.trace) :
    sl3UpToBasis G (fun K => K = H) := by
  classical
  let := Fintype.ofFinite G
  let := invertibleOfNonzero (show (Nat.card G : ℂ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
  let ρ := sl3Rep G.subtype
  let σ := sl3Rep (H.subtype.comp e.toMonoidHom)
  have eq : σ.character = ρ.character := by
    funext g
    change LinearMap.trace ℂ _ (e g).val.val.toLin' = LinearMap.trace ℂ _ g.val.val.toLin'
    rw [Matrix.trace_toLin'_eq,Matrix.trace_toLin'_eq,t]
  have same := card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
  rw [eq,card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ] at same
  have nt : Nontrivial (ρ.IntertwiningMap ρ) := by
    refine ⟨IntertwiningMap.id ρ,0,fun h => ?_⟩
    have a := congrArg (fun f : ρ.IntertwiningMap ρ => f (fun _ => 1) 0) h
    exact one_ne_zero (α:=ℂ) a
  have pos : 0 < finrank ℂ (ρ.IntertwiningMap σ) := by
    rw [← (Nat.cast_injective (R:=ℂ) same)]
    exact Module.finrank_pos
  have := Module.finrank_pos_iff.mp pos
  obtain ⟨f,hf⟩ := exists_ne (0 : ρ.IntertwiningMap σ)
  have u (g : G) (v : Vec3C) : f (g.val.val *ᵥ v) = (e g).val.val *ᵥ f v :=
    IntertwiningMap.isIntertwining ρ σ f g v
  have inj : Function.Injective f.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    by_contra ne
    refine irr ⟨_,ne,?_,?_⟩
    · intro h
      apply hf
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      exact (show f v = 0 from LinearMap.mem_ker.mp (by rw [h]; trivial))
    · intro g hg v hv
      change f v = 0 at hv
      change f (g.val *ᵥ v) = 0
      rw [u ⟨g,hg⟩,hv,mulVec_zero]
  let F := LinearEquiv.ofInjectiveEndo f.toLinearMap inj
  let M := LinearMap.toMatrix' F.toLinearMap
  have hd : M.det ≠ 0 := (F.isUnit_det (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)).ne_zero
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq M.det⁻¹ (by decide : 0 < 3)
  let P : SL3C := ⟨r • M, by rw [det_smul,Fintype.card_fin,hr,inv_mul_cancel₀ hd]⟩
  have act (v : Vec3C) : P.val *ᵥ v = r • f v := by simp [P,M,smul_mulVec]; rfl
  have conj (g : G) : P*g.val*P⁻¹ = (e g).val := by
    apply mul_inv_eq_iff_eq_mul.mpr
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,← mulVec_mulVec,
      ← mulVec_mulVec,act,act,u,mulVec_smul]
  refine ⟨P,le_antisymm ?_ ?_⟩
  · rintro _ ⟨g,hg,rfl⟩
    change P*g*P⁻¹ ∈ H
    rw [conj ⟨g,hg⟩]; exact (e ⟨g,hg⟩).property
  · intro y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    exact ⟨x,x.property,(conj x).trans (congrArg Subtype.val hx)⟩

end
