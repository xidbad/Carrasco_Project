import Mathlib.Analysis.Complex.Polynomial.Basic
import SL3.Common.Basic

/-! §§3.1–3.2　基底変換の行列式を 1 に正規化する。 -/
open Matrix Module
noncomputable section

-- ℂ³ の三つの基底ベクトルからなる順序付き基底を表す。
abbrev SL3Basis := Basis (Fin 3) ℂ Vec3C

-- 指定した基底での全行列の座標表示を、行列式 1 の同一の行列による共役で実現する。
theorem sl3Coordinates (b : SL3Basis) :
    ∃ P : SL3C, ∀ (g : SL3C) i j,
      (P * g * P⁻¹).val i j = b.equivFun (g.val *ᵥ b j) i := by
  let M := LinearMap.toMatrix' b.equivFun.toLinearMap
  have hd : M.det ≠ 0 :=
    (b.equivFun.isUnit_det (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)).ne_zero
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq M.det⁻¹ (by decide : 0 < 3)
  have hn : r ≠ 0 := by intro e; simp [e] at hr; exact hd hr.symm
  let P : SL3C := ⟨r • M, by rw [det_smul,Fintype.card_fin,hr,inv_mul_cancel₀ hd]⟩
  have act (x : Vec3C) : P.val *ᵥ x = r • b.equivFun x := by
    simp [P,M,smul_mulVec]
  refine ⟨P,fun g i j => ?_⟩
  have ej : b.equivFun (b j) = Pi.single j 1 := by
    ext k
    simp [Basis.equivFun_self,Pi.single_apply,eq_comm]
  have e : (P * g * P⁻¹).val *ᵥ (P.val *ᵥ b j) = P.val *ᵥ (g.val *ᵥ b j) := by
    rw [mulVec_mulVec, mulVec_mulVec]
    change ((P*g*P⁻¹)*P).val *ᵥ b j = (P*g).val *ᵥ b j
    simp
  rw [act,act,ej,mulVec_smul,mulVec_single] at e
  simpa [hn] using congrFun e i

end
