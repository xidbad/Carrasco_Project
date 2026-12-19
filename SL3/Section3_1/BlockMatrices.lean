import SL2.Section2_6.BinaryOctahedral
import SL3.Section3_1.CyclicExtension
import SL2.Section2_7.Representations

/-! §3.1.2 p.35　第2章の生成行列とブロックの照合。 -/
open Matrix MatrixGroups Subgroup Complex
noncomputable section

theorem sl3BlockA (q : ℕ) : sl3RootDiag2 (2*q) = sl3Lift2 (A q) := by
  apply Units.ext
  change !![ε (2*q),0;0,(ε (2*q))⁻¹] = (A q).val
  ext u v
  fin_cases u <;> fin_cases v <;> simp [A,M]

theorem sl3BlockJ : sl3J2 = sl3Lift2 j := by apply Units.ext; rfl

theorem sl3BlockI : sl3Diag2 I I_ne_zero = sl3Lift2 i := by
  apply Units.ext
  change !![I,0;0,I⁻¹] = i.val
  simp [i]

-- p.35 の四面体の生成元は §2.5 の B と積を取ると ij になる。
theorem sl3BlockT : sl3Tetra2 * sl3Lift2 B = sl3Lift2 (i*j) := by
  apply Units.ext
  change ((1/2 : ℂ) • !![1+I,-1+I;1+I,1-I]) * B.val = i.val * j.val
  ext u v
  fin_cases u <;> fin_cases v <;> simp [B,i,j] <;> ring_nf <;>
    simp [I_sq]

theorem sl3BlockC : sl3RootDiag2 8 = sl3Lift2 C := by
  have h : sl3Root 8 = (1 / (Real.sqrt 2 : ℂ)) * (1+I) := by
    rw [sl3Root,show 2 * (Real.pi : ℂ) * I / (8 : ℕ) = ↑(Real.pi/4)*I by push_cast; ring,
      exp_mul_I,← ofReal_cos,← ofReal_sin,Real.cos_pi_div_four,Real.sin_pi_div_four]
    push_cast
    have e : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    field_simp
    linear_combination (1+I)*e
  have k : (sl3Root 8)⁻¹ = (1 / (Real.sqrt 2 : ℂ)) * (1-I) := by
    apply inv_eq_of_mul_eq_one_right
    rw [h]
    field_simp
    rw [← ofReal_pow,Real.sq_sqrt (by norm_num)]
    push_cast
    linear_combination -I_sq
  apply Units.ext
  change !![sl3Root 8,0;0,(sl3Root 8)⁻¹] = C.val
  rw [k,h]
  ext u v
  fin_cases u <;> fin_cases v <;> simp [C]

theorem sl3BlockD : sl3RootDiag2 5 ^ 3 = sl3Lift2 D := by
  have r : (ε 5)^5 = 1 := (Complex.isPrimitiveRoot_exp 5 (by decide)).pow_eq_one
  have k : ((ε 5)⁻¹)^3 = (ε 5)^2 := by
    rw [_root_.inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]; exact r
  apply Units.ext
  change (!![ε 5,0;0,(ε 5)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ)^3 = D.val
  rw [show (!![ε 5,0;0,(ε 5)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) = diagonal ![ε 5,(ε 5)⁻¹] by
        ext u v; fin_cases u <;> fin_cases v <;> simp, diagonal_pow]
  ext u v
  fin_cases u <;> fin_cases v <;> simp [D,k]

theorem sl3BlockE : sl3Icosa2 = sl3Lift2 E := by
  apply Units.ext
  change (Real.sqrt 5 : ℂ)⁻¹ • !![-ε 5 + ε 5^4, ε 5^2-ε 5^3; ε 5^2-ε 5^3,-(-ε 5+ε 5^4)] = E.val
  simp [E,one_div,sub_eq_add_neg,add_comm]

end
