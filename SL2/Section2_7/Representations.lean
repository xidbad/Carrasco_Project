import SL2.Common.UnitaryGenerators
import SL2.Section2_7.Cosets

/-! # §2.7　生成元の四元数表示と二元生成 -/

open MatrixGroups Matrix Complex SpecialLinearGroup Equiv Quaternion

noncomputable section

-- 原始5乗根の複素共役はその4乗である。
theorem conj_fifth : star (ε 5) = ε 5 ^ 4 := by
  have he : star (ε 5) = (ε 5)⁻¹ := by
    unfold ε
    rw [Complex.star_def, ← Complex.exp_conj,← Complex.exp_neg]
    simp [map_ofNat,neg_div]
  rw [he]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', (isPrimitiveRoot_epsilon (n := 5) (by decide)).pow_eq_one]

-- 原始5乗根の二乗の複素共役はその三乗である。
theorem conj_square : star (ε 5 ^ 2) = ε 5 ^ 3 := by
  have h : ε 5 ^ 5 = 1 := (isPrimitiveRoot_epsilon (by decide)).pow_eq_one
  rw [star_pow,conj_fifth,← pow_mul,pow_eq_pow_mod 8 h]

-- 対角生成元 D を SU(2) の元として定める。
def Du : SU 2 := ⟨D.val, unitary_of_entries D (by simp [D])
  (by change ε 5 ^ 2 = star (ε 5 ^ 3); rw [← conj_square,star_star])⟩

-- 生成行列 E を SU(2) の元として定める。
def Eu : SU 2 := ⟨E.val, unitary_of_entries E (by
    have h : star (ε 5 ^ 3) = ε 5 ^ 2 := by rw [← conj_square,star_star]
    change _ * (ε 5 ^ 2 - ε 5 ^ 3) = -star ((1 / (↑(Real.sqrt 5) : ℂ)) * (ε 5 ^ 2 - ε 5 ^ 3))
    rw [star_mul, star_sub, conj_square, h]
    simp; ring) (by
    have h : star (ε 5 ^ 4) = ε 5 := by rw [← conj_fifth,star_star]
    change _ * (ε 5 - ε 5 ^ 4) = star ((1 / (↑(Real.sqrt 5) : ℂ)) * (-ε 5 + ε 5 ^ 4))
    rw [star_mul, star_add, star_neg, conj_fifth,h]
    simp; ring)⟩

-- j、D、E の持ち上げが生成する二項二十面体群を定める。
def BI120_binary : Subgroup (SU 2) := Subgroup.closure {J, Du, Eu}

-- 二項二十面体群の行列像が標準部分群 BI₁₂₀ に一致することを示す。
theorem BI120_matrices : BI120_binary.map su2ToSL = BI120_subgroup := by
  rw [BI120_binary,MonoidHom.map_closure]
  simp only [Set.image_insert_eq,Set.image_singleton]
  rfl

-- 二項二十面体群の位数は 120 である。
theorem BI120_cardinality : Nat.card BI120_binary = 120 :=
  (matrix_card (BI120_matrices)).trans (binary_icosahedral_order)

-- 二項二十面体群は生成元 J を含む。
theorem BI120_contains_J : J ∈ BI120_binary := Subgroup.subset_closure (by simp)

-- 二項二十面体群の回転像の位数は 60 である。
theorem BI120_rotation_order : Nat.card BI120_binary.Gbar = 60 :=
  rotation_card BI120_contains_J (by rw [BI120_cardinality]) (by omega)

-- 二十面体の回転像の全逆像は二項二十面体群に等しい。
theorem BI120_preimage : BI120_binary.Gbar.comap su2ToSO3 = BI120_binary :=
  full_preimage BI120_contains_J

/-- §2.7.1　四元数表示。 -/
def BI120_quaternions : Subgroup U := Subgroup.closure {fSU J, fSU Du, fSU Eu}

-- 二項二十面体群の四元数への像を生成部分群で表す。
theorem BI120_quaternion_image : BI120_binary.map fSU = BI120_quaternions := by
  rw [BI120_binary, MonoidHom.map_closure]
  simp only [Set.image_insert_eq, Set.image_singleton, BI120_quaternions]

-- 二項二十面体群の行列表示と四元数表示は同型である。
theorem BI120_quaternion_iso : Nonempty (↥(BI120_subgroup) ≃* ↥(BI120_quaternions)) := by
  rw [← BI120_matrices, ← BI120_quaternion_image]
  exact ⟨(BI120_binary.equivMapOfInjective su2ToSL faithful).symm.trans
    (BI120_binary.equivMapOfInjective fSU SU2_equiv_U.injective)⟩

-- D に対応する四元数を原始5乗根の冪の実部と虚部で表す。
theorem quaternion_D : (fSU Du).val =
    (⟨(ε 5 ^ 3).re,(ε 5 ^ 3).im,0,0⟩ : Quaternion ℝ) := by
  change SU2_to_U D.val = _
  simp [SU2_to_U,D]

-- E に対応する純虚四元数の成分を求める。
theorem quaternion_E : (fSU Eu).val =
    (⟨0, E.val 0 0 |>.im, 0, E.val 0 1 |>.im⟩ : Quaternion ℝ) := by
  change SU2_to_U E.val = _
  have h : (ε 5 ^ 4).re = (ε 5).re := by rw [← conj_fifth]; rfl
  have k : (ε 5 ^ 3).re = (ε 5 ^ 2).re := by rw [← conj_square]; rfl
  simp [SU2_to_U,E,Complex.mul_re,Complex.mul_im,h,k]

/-- jE = −Ej より、原典 p. 28 の (BC)³ = −I₂ はこの行列では成立しない。 -/
theorem BI120_relations : D^5 = 1 ∧ j^4 = 1 ∧ E^2 = -1 ∧ (j*E)^2 = -1 := by
  refine ⟨D_five,?_,by rw [sq,E_sq],?_⟩
  · rw [show 4 = 2*2 by decide,pow_mul,sq j,j_sq,sq]; simp
  · rw [sq,← mul_assoc,jE,neg_mul,mul_assoc,j_sq]
    simp [E_sq]

/-- 原始根 ε = exp(2πi/5) を選ぶと δ は正の平方根。 -/
theorem delta_positive : delta (ε 5) = (↑(Real.sqrt 5) : ℂ) := by
  have hs : (↑(Real.sqrt 5) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (delta_sq.trans hs.symm) with h | h
  · exact h
  have he : (ε 5).re = Real.cos (2 * Real.pi / 5) := by
    rw [show ε 5 = exp (↑(2 * Real.pi / 5 : ℝ) * I) by unfold ε; push_cast; ring_nf]
    exact exp_ofReal_mul_I_re _
  have hp : 0 < (ε 5).re := by
    rw [he]
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have h4 : (ε 5 ^ 4).re = (ε 5).re := by rw [← conj_fifth]; rfl
  have hh := congrArg Complex.re h
  have hr := congrArg Complex.re root_sum
  simp only [delta,add_re,sub_re,one_re,zero_re,neg_re,ofReal_re,h4] at hh hr
  linarith [Real.sqrt_nonneg 5]

-- 分母を払った行列の等式から E Dᵏ E = Dˡ E r を導く。
theorem BI120_move (k l : ℕ) (r : SL(2, ℂ))
    (he : N (ε 5) * (D ^ k).val * N (ε 5) =
      delta (ε 5) • ((D ^ l).val * N (ε 5) * r.val)) :
    E * D ^ k * E = D ^ l * E * r := by
  have hn : (↑(Real.sqrt 5) : ℂ) ≠ 0 := by simp
  have hE : E.val = (↑(Real.sqrt 5) : ℂ)⁻¹ • N (ε 5) := by simp [E,N]
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul,hE,Matrix.smul_mul,Matrix.mul_smul,he,delta_positive]
  simp only [smul_smul,mul_assoc,inv_mul_cancel₀ hn,mul_one]

-- k が 1 と 2 の場合に E Dᵏ E の具体的な書き換えを与える。
theorem BI120_moves : E * D ^ 1 * E = D ^ 4 * E * -(D ^ 4) ∧
    E * D ^ 2 * E = D ^ 2 * E * -(D ^ 3 * j) := by
  have hp : ε 5 ^ 5 = 1 := (isPrimitiveRoot_epsilon (by decide)).pow_eq_one
  constructor <;> apply BI120_move
  all_goals
    simp only [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_mul, D_entries]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [N,delta,j,Matrix.mul_fin_two] <;> ring_nf <;>
      simp only [hp, pow_eq_pow_mod 6 hp, pow_eq_pow_mod 7 hp, pow_eq_pow_mod 8 hp,
        pow_eq_pow_mod 9 hp, pow_eq_pow_mod 10 hp, pow_eq_pow_mod 11 hp,
        pow_eq_pow_mod 12 hp, pow_eq_pow_mod 13 hp, pow_eq_pow_mod 14 hp,
        pow_eq_pow_mod 15 hp] <;> norm_num <;> ring

/-- p. 28 の記号 AC はこのファイルでは DE。指定された原始根では3乗は +I₂ となる。 -/
theorem DE_cube : (D * E)^3 = 1 := by
  have h := BI120_moves.1
  rw [pow_one] at h
  have h4 : D^4 = D⁻¹ := inv_eq_of_mul_eq_one_right (by rw [← pow_succ'];exact D_five) |>.symm
  rw [h4] at h
  calc
    _ = D * (E * D * E) * D * E := by simp [pow_succ,mul_assoc]
    _ = 1 := by rw [h]; simp [mul_assoc,E_sq]

-- 二項二十面体群は D と E の持ち上げだけで生成できる。
theorem BI120_two_generators : BI120_binary = Subgroup.closure {Du,Eu} := by
  let P := Subgroup.closure ({Du,Eu} : Set (SU 2))
  let L := P.map su2ToSL
  have hd : D ∈ L := ⟨Du,Subgroup.subset_closure (by simp),rfl⟩
  have he : E ∈ L := ⟨Eu,Subgroup.subset_closure (by simp),rfl⟩
  have hn : (-1 : SL(2, ℂ)) ∈ L := E_sq ▸ L.mul_mem he he
  have hm := L.mul_mem (L.mul_mem he (L.pow_mem hd 2)) he
  rw [BI120_moves.2,L.mul_mem_cancel_left (L.mul_mem (L.pow_mem hd _) he)] at hm
  have hj : j ∈ L := by
    have h' := L.mul_mem hn hm
    simpa [L.mul_mem_cancel_left (L.pow_mem hd 3)] using h'
  have hJ : J ∈ P := by
    obtain ⟨u,hu,heq⟩ := hj
    exact (show u = J from faithful heq) ▸ hu
  apply le_antisymm
  · rw [BI120_binary,Subgroup.closure_le,Set.insert_subset_iff]
    exact ⟨hJ,Subgroup.subset_closure⟩
  · exact Subgroup.closure_mono (Set.subset_insert _ _)

end
