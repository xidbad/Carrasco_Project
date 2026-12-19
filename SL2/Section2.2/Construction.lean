import SL2.«Section2.2».Coordinates
import SL2.«Section2.2».Polyhedra

/-! # §2.2 Step 3（pp. 15–20）生成元と共役の持ち上げ、有限部分群の回転群への帰着 -/

open Matrix MatrixGroups Quaternion MulAction

noncomputable section

variable (K : Subgroup (SO 3)) [Finite K]

/-- 任意の回転から角度と行列を取り出す。同じ回転を与える行列は符号の違いだけ。 -/
theorem recover_matrix (R : SO 3) :
    ∃ (A : SU 2) (s t u : ℝ), su2ToSO3 A = R ∧ A.val = diagRotation s * g2 t * diagRotation u ∧
      ∀ B : SU 2, su2ToSO3 B = R ↔ B = A ∨ B = minusI * A := by
  obtain ⟨A,rfl⟩ := su2ToSO3_surjective R
  obtain ⟨s,t,u,h⟩ := factorization A
  refine ⟨A,s,t,u,rfl,h,fun B => ?_⟩
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, kernel_iff, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul]

/-- 各生成元の持ち上げを一つずつ選び、核の生成元 −I₂ を加える。 -/
theorem lift_generators (S : Set (SU 2)) :
    liftGroup (Subgroup.closure (su2ToSO3 '' S)) =
      Subgroup.closure (insert minusI S) := by
  rw [← MonoidHom.map_closure, liftGroup, Subgroup.comap_map_eq, su2ToSO3_ker,
    plusminusI, ← Subgroup.closure_union]
  congr 1
  ext x
  simp

omit [Finite K] in
/-- 回転群での共役は任意の持ち上げによる共役に移る。 -/
theorem lift_conj (A : SU 2) :
    liftGroup (K.map (MulAut.conj (su2ToSO3 A)).toMonoidHom) =
      (liftGroup K).map (MulAut.conj A).toMonoidHom := by
  ext x
  change (∃ y ∈ K, su2ToSO3 A * y * (su2ToSO3 A)⁻¹ = su2ToSO3 x) ↔
    ∃ y : SU 2, su2ToSO3 y ∈ K ∧ A * y * A⁻¹ = x
  constructor
  · rintro ⟨y,hy,he⟩
    refine ⟨A⁻¹ * x * A,?_,by group⟩
    rw [map_mul,map_mul,map_inv,← he]
    simpa [mul_assoc] using hy
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,by rw [map_mul,map_mul,map_inv]⟩

/-- 有限部分群を原典の手順に従って回転群に帰着する。
共役先 H と K = π(H) を明示する。 -/
theorem construction (G : Subgroup SL(2, ℂ)) [Finite G] :
    ∃ (Q : SL(2, ℂ)) (H : Subgroup (SU 2)) (e : G ≃* H),
      (∀ g : G, (e g).val.val = (Q * g.val * Q⁻¹).val) ∧
      Finite H.Gbar ∧ (IsCyclic G ∨
        (H = liftGroup H.Gbar ∧ Nat.card G = 2 * Nat.card H.Gbar ∧
          ThreeOrbitData H.Gbar)) := by
  obtain ⟨Q,f,hf,hQ⟩ := unitarize G
  let H := f.range
  let e : G ≃* H := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ he => hf (congrArg Subtype.val he), f.rangeRestrict_surjective⟩
  have : Finite H := Finite.of_injective _ e.symm.injective
  have hi : Finite H.Gbar := Finite.of_surjective _ (su2ToSO3.subgroupMap_surjective H)
  refine ⟨Q,H,e,hQ,hi,?_⟩
  rcases reduction H with ⟨he,hn⟩ | ⟨_,hc,_⟩
  · rcases five_types H.Gbar with ⟨_,hc⟩ | hd
    · rw [← he] at hc
      exact .inl (isCyclic_of_surjective _ e.symm.surjective)
    · exact .inr ⟨he,(Nat.card_congr e.toEquiv).trans hn,hd⟩
  · exact .inl (isCyclic_of_surjective _ e.symm.surjective)

end
