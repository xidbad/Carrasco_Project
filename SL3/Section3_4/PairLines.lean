import SL3.Section3_1.Reducible
import SL3.Section3_4.PairBlocks

/-! 定理38 (p.46)。重複する固有値に対応する二つの平面の共通部分から不変直線を得る。 -/
open Matrix Module Subgroup
noncomputable section

theorem sl3PlaneEigen {x P : SL3C} {a b : ℂ}
    (d : (P*x*P⁻¹).val = diagonal ![a,a,b]) {v : Vec3C} (hv : (P.val *ᵥ v) 2 = 0) :
    x.val *ᵥ v = a • v := by
  have h : (P*x*P⁻¹).val *ᵥ (P.val *ᵥ v) = a • (P.val *ᵥ v) := by
    rw [d]
    ext i
    fin_cases i <;> simp [mulVec_diagonal,hv]
  rw [mulVec_mulVec,← SpecialLinearGroup.coe_mul,inv_mul_cancel_right,
    SpecialLinearGroup.coe_mul,← mulVec_mulVec] at h
  have e := congrArg (fun z => (P⁻¹).val *ᵥ z) h
  simp only [mulVec_smul,mulVec_mulVec,← SpecialLinearGroup.coe_mul,
    inv_mul_cancel_left,inv_mul_cancel,SpecialLinearGroup.coe_one,one_mulVec] at e
  exact e

theorem sl3PairLine {x y P Q : SL3C} {a b : ℂ}
    (d : (P*x*P⁻¹).val = diagonal ![a,a,b]) (e : (Q*y*Q⁻¹).val = diagonal ![a,a,b]) :
    sl3Reducible (Subgroup.closure ({x,y} : Set SL3C)) := by
  let f : Vec3C →ₗ[ℂ] ℂ := (LinearMap.proj 2).comp P.val.mulVecLin
  let g : Vec3C →ₗ[ℂ] ℂ := (LinearMap.proj 2).comp Q.val.mulVecLin
  have ker : (f.prod g).ker ≠ ⊥ := by
    intro h
    have bad := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    simp [Vec3C,Module.finrank_prod] at bad
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
  change (f v,g v) = (0,0) at hv
  have hx := sl3PlaneEigen (v:=v) d (congrArg Prod.fst hv)
  have hy := sl3PlaneEigen (v:=v) e (congrArg Prod.snd hv)
  let L := Submodule.span ℂ ({v} : Set Vec3C)
  have eig (k : SL3C) (hk : k ∈ Subgroup.closure ({x,y} : Set SL3C)) :
      ∃ t : ℂ, k.val *ᵥ v = t • v := by
    induction hk using Subgroup.closure_induction with
    | mem k hk =>
      rcases hk with rfl|h
      · exact ⟨a,hx⟩
      · rw [Set.mem_singleton_iff] at h; exact ⟨a,h ▸ hy⟩
    | one => exact ⟨1,by simp⟩
    | mul k l _ _ h i =>
      obtain ⟨s,hs⟩ := h
      obtain ⟨t,ht⟩ := i
      exact ⟨t*s,by rw [SpecialLinearGroup.coe_mul,← mulVec_mulVec,ht,mulVec_smul,hs,mul_smul]⟩
    | inv k _ h =>
      obtain ⟨t,ht⟩ := h
      have u := congrArg (fun z => (k⁻¹).val *ᵥ z) ht
      simp only [mulVec_smul,mulVec_mulVec,← SpecialLinearGroup.coe_mul,inv_mul_cancel,
        SpecialLinearGroup.coe_one,one_mulVec] at u
      have n : t ≠ 0 := by intro r; rw [r,zero_smul] at u; contradiction
      exact ⟨t⁻¹,by rw [eq_inv_smul_iff₀ n]; exact u.symm⟩
  refine ⟨L,mt Submodule.span_singleton_eq_bot.mp nv,?_,?_⟩
  · intro h
    have u : finrank ℂ L = 1 := finrank_span_singleton nv
    rw [h,finrank_top] at u
    simp [Vec3C] at u
  · intro k hk w hw
    obtain ⟨t,ht⟩ := eig k hk
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact Submodule.mem_span_singleton.mpr ⟨s*t,by rw [mulVec_smul,ht,mul_smul]⟩

end
