import SL2.SU2.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # 定義5・注意6・例7と命題10（pp. 8–10）

有限部分群の作用で平均したエルミート内積と、その内積を移す行列によるユニタリ化。
標準内積と群平均は第1引数で線形とし、mathlib の内積構造を作るときだけ引数を交換する。
-/

open MatrixGroups Matrix Complex SpecialLinearGroup

set_option quotPrecheck false

noncomputable section

variable (G : Subgroup SL(2, ℂ)) [Fintype G]


notation "⟪"u", "v"⟫" => u ⬝ᵥ star v  -- 標準内積

-- 第一引数の加法性
lemma standardInner_add_left (u v w : Fin 2 → ℂ) :
    ⟪u + v, w⟫ = ⟪u, w⟫ + ⟪v, w⟫ := by
  simp [add_dotProduct]

-- スカラー倍
lemma standardInner_smul_left (c : ℂ) (u v : Fin 2 → ℂ) :
    ⟪c • u, v⟫ = c * ⟪u, v⟫ := by
  simp [smul_dotProduct]

-- 共役対称性
lemma standardInner_conj_symm (u v : Fin 2 → ℂ) :
    ⟪u, v⟫ = star (⟪v, u⟫) := by
  simp [mul_comm]

-- 非負性
lemma standardInner_self (u : Fin 2 → ℂ) :
    ⟪u, u⟫ = ((normSq (u 0) + normSq (u 1) : ℝ) : ℂ) := by
  simp [dotProduct, Fin.sum_univ_two, Complex.mul_conj]

lemma standardInner_self_nonneg (u : Fin 2 → ℂ) : 0 ≤ (⟪u, u⟫).re := by
  rw [standardInner_self, Complex.ofReal_re]
  exact add_nonneg (normSq_nonneg _) (normSq_nonneg _)


-- 等号成立の必要十分条件
lemma standardInner_self_eq_zero_iff (u : Fin 2 → ℂ) : ⟪u, u⟫ = 0 ↔ u = 0 := by
  rw [standardInner_self, Complex.ofReal_eq_zero, add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _)]
  simp only [normSq_eq_zero]
  exact ⟨fun ⟨h₀, h₁⟩ => funext fun i => by fin_cases i <;> assumption,
    fun h => by simp [h]⟩


-- 第二引数についても加法性が成り立つ
lemma standardInner_add_right (u v w : Fin 2 → ℂ) :
    ⟪u, v + w⟫ = ⟪u, v⟫ + ⟪u, w⟫ := by
  simp [dotProduct_add]

-- 第二引数のスカラー倍, 共役線形
lemma standardInner_smul_right (c : ℂ) (u v : Fin 2 → ℂ) :
    ⟪u, c • v⟫ = star c * ⟪u, v⟫ := by
  simp [dotProduct, Fin.sum_univ_two, mul_left_comm, mul_add]


/-- 原典の標準内積を有限群の作用で平均する。 -/
def avgInner (u v : Fin 2 → ℂ) : ℂ :=
    (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ⟪g.val.val *ᵥ u, g.val.val *ᵥ v⟫

notation "⟪"u", "v"⟫_G" => avgInner G u v  -- 平均内積

-- 第一引数の加法性
lemma avgInner_add_left (u v w : Fin 2 → ℂ) : ⟪u + v, w⟫_G = ⟪u, w⟫_G + ⟪v, w⟫_G := by
  simp [avgInner, mulVec_add, Finset.sum_add_distrib]; ring

-- 第一引数のスカラー同次性
lemma avgInner_smul_left (c : ℂ) (u v : Fin 2 → ℂ) :
    ⟪c • u, v⟫_G = c * ⟪u, v⟫_G := by
  simp [avgInner, mulVec_smul, Finset.mul_sum _ _ _, mul_left_comm]

-- 共役対称性
lemma avgInner_conj_symm (u v : Fin 2 → ℂ) : ⟪u, v⟫_G = (starRingEnd ℂ) (⟪v, u⟫_G) := by
  simp [avgInner, mul_comm]

-- 非負性
lemma avgInner_self_nonneg (u : Fin 2 → ℂ) : 0 ≤ (⟪u, u⟫_G).re := by
  simp_all [avgInner]
  apply mul_nonneg
  · exact inv_nonneg.2 (Nat.cast_nonneg _)
  · apply Finset.sum_nonneg
    intro g gmem
    apply add_nonneg
    · apply add_nonneg
      · apply mul_self_nonneg
      · apply mul_self_nonneg
    · apply add_nonneg
      · apply mul_self_nonneg
      · apply mul_self_nonneg


-- 等号成立の必要十分条件
lemma avgInner_self_eq_zero_iff (u : Fin 2 → ℂ) : ⟪u, u⟫_G = 0 ↔ u = 0 := by
  have h₁ (h : ⟪u, u⟫_G = 0) : u = 0 := by
    contrapose! h
    refine' ne_of_apply_ne Complex.re _
    simp [avgInner]
    refine' ne_of_gt (lt_of_lt_of_le _ (Finset.single_le_sum (fun x _ => _) (Finset.mem_univ 1)))
    · simp
      exact not_le.mp fun h' => h <| by ext i; fin_cases i <;> norm_num [Complex.ext_iff] <;> constructor <;> nlinarith
    · nlinarith
  exact ⟨h₁, fun h => by simp [h, avgInner]⟩


-- G-不変性(ユニタリ性), ∀ g ∈ G は平均内積を保つ
theorem avgInner_invariant (g : G) (u v : Fin 2 → ℂ) : ⟪g *ᵥ u, g *ᵥ v⟫_G = ⟪u, v⟫_G := by
  simp only [avgInner]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight g)]
  simp [mulVec_mulVec]

-- 平均内積の定義展開
lemma avgInner_eq_sum (u v : Fin 2 → ℂ) :
    ⟪u, v⟫_G = (Fintype.card G : ℂ)⁻¹ *
      ∑ g : G, ⟪g.val.val *ᵥ u, g.val.val *ᵥ v⟫ := rfl

-- 平均内積も第一引数で線形、第二引数で共役線形であることを確認する。
lemma avgInner_add_right (u v w : Fin 2 → ℂ) :
    ⟪u, v + w⟫_G = ⟪u, v⟫_G + ⟪u, w⟫_G := by
  simp [avgInner, mulVec_add, Finset.sum_add_distrib, mul_add]

lemma avgInner_smul_right (c : ℂ) (u v : Fin 2 → ℂ) :
    ⟪u, c • v⟫_G = star c * ⟪u, v⟫_G := by
  simp [avgInner, mulVec_smul, ← Finset.mul_sum, mul_left_comm]


-- 平均内積が内積空間の公理を満たすことを確認する。
@[reducible]
def avgInnerCore : InnerProductSpace.Core ℂ (Fin 2 → ℂ) where
  inner := fun u v => ⟪v, u⟫_G  -- mathlib の内積空間の定義では、第一引数で共役線形、第二引数で線形にするために入れ替える。
  conj_inner_symm := by
    intro x y
    exact Eq.symm (avgInner_conj_symm G y x)
  re_inner_nonneg := by
    intro x
    exact avgInner_self_nonneg G x
  add_left := by
    intro x y z
    exact avgInner_add_right G z x y
  smul_left := by
    intro x y r
    exact avgInner_smul_right G r y x
  definite := by
    intro x h
    exact (avgInner_self_eq_zero_iff G x).mp h


/-- 有限次元の複素正方行列がユニタリであることと、標準内積を保つことは同値である。 -/
lemma mem_unitaryGroup_iff_preserves_inner {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℂ) :  -- 有限かつ等価性判定可能
    A ∈ Matrix.unitaryGroup ι ℂ ↔ ∀ u v : ι → ℂ, ⟪A *ᵥ u, A *ᵥ v⟫ = ⟪u, v⟫ := by
  constructor
  · intro hA u v
    have h : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
    rw [dotProduct_comm (A *ᵥ u), star_mulVec, dotProduct_mulVec, vecMul_vecMul,
      h, vecMul_one, dotProduct_comm]
  · intro h
    apply Matrix.mem_unitaryGroup_iff'.mpr  -- unitary ↔ Aᴴ * A = 1
    ext i j
    have hij := h (Pi.single j 1) (Pi.single i 1)  -- h に基底ベクトルを代入
    rw [dotProduct_comm (A *ᵥ Pi.single j 1)] at hij
    simpa [Matrix.mul_apply, dotProduct, Pi.single_apply, Matrix.one_apply] using hij  -- hij とゴールを変形して同じになったら終了


/-- 平均内積で正規直交化した基底の座標行列 U は、平均内積を標準内積へ移す。 -/
lemma exists_matrix_of_avgInner :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, IsUnit U.det ∧
      ∀ u v, ⟪u, v⟫_G = ⟪U *ᵥ u, U *ᵥ v⟫ := by
  let := (avgInnerCore G).toNormedAddCommGroup  -- 平均内積からノルム加法群の構造を作る, ‖u‖_G = √⟨u, u⟩_G.re
  let := InnerProductSpace.ofCore (avgInnerCore G).toCore  -- 平均内積から内積空間の構造を作る
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℂ) (ι := Fin 2) (E := Fin 2 → ℂ)
    (Module.finrank_pi ℂ) (fun i => Pi.single i 1)  -- グラムシュミット法で平均内積の正規直交基底を作る
  let e := b.toBasis.equivFun  -- b₀ ↦ e₀, b₁ ↦ e₁ の線形同型, u = c₀ b₀ + c₁ b₁ → e u = (c₀, c₁)
  let U := LinearMap.toMatrix' e.toLinearMap  -- U *ᵥ u = e u, e を標準基底で行列表示
  have hU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det _).mp  -- U が正則であること, e が全単射 → 表現行列Uは正則
    (LinearMap.isUnit_toMatrix'_iff.mpr ((Module.End.isUnit_iff _).mpr e.bijective))
  have h_inner (u v : Fin 2 → ℂ) : avgInner G u v = ⟪U *ᵥ u, U *ᵥ v⟫ := by
    simp only [U, LinearMap.toMatrix'_mulVec]
    -- 正規直交基底で表示すると、平均内積は座標の標準内積に等しい。
    /- b₀, b₁ は平均内積の正規直交基底, u = a₀b₀ + a₁b₁, v = c₀b₀ + c₁b₁ のとき,
    ⟪u, v⟫_G = ⟪a₀b₀ + a₁b₁, c₀b₀ + c₁b₁⟫_G
    = ⟪a₀b₀, c₀b₀⟫_G + ⟪a₀b₀, c₁b₁⟫_G + ⟪a₁b₁, c₀b₀⟫_G + ⟪a₁b₁, c₁b₁⟫_G
    = a₀ * conj(c₀) * ⟪b₀, b₀⟫_G + a₀ * conj(c₁) * ⟪b₀, b₁⟫_G + a₁ * conj(c₀) * ⟪b₁, b₀⟫_G + a₁ * conj(c₁) * ⟪b₁, b₁⟫_G
    = a₀ * conj(c₀) + a₁ * conj(c₁) = ⟪(a₀, a₁), (c₀, c₁)⟫ = ⟪Uu, Uv⟫ -/
    have coords {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (basis : OrthonormalBasis (Fin 2) ℂ E) (x y : E) :
        inner ℂ y x = ⟪basis.toBasis.equivFun x, basis.toBasis.equivFun y⟫ := by
      rw [basis.coe_toBasis_repr]
      exact (basis.repr.inner_map_map y x).symm
    exact coords b u v
  exact ⟨U, hU, h_inner⟩


/-- 平均内積を標準内積へ移す基底変換を GL(2, ℂ) の元として取る。 -/
lemma exists_matrix_of_avgInner' :
    ∃ U : GL (Fin 2) ℂ, ∀ u v, ⟪u, v⟫_G = ⟪U.val *ᵥ u, U.val *ᵥ v⟫ := by
  let := (avgInnerCore G).toNormedAddCommGroup  -- 平均内積からノルム加法群の構造を作る, ‖u‖_G = √⟨u, u⟩_G.re
  let := InnerProductSpace.ofCore (avgInnerCore G).toCore  -- 平均内積から内積空間の構造を作る
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℂ) (ι := Fin 2) (E := Fin 2 → ℂ)
    (Module.finrank_pi ℂ) (fun i => Pi.single i 1)  -- グラムシュミット法で平均内積の正規直交基底を作る
  let e := b.toBasis.equivFun  -- b₀ ↦ e₀, b₁ ↦ e₁ の線形同型, u = c₀ b₀ + c₁ b₁ → e u = (c₀, c₁)
  let U := LinearMap.toMatrix' e.toLinearMap  -- U *ᵥ u = e u, e を標準基底で行列表示
  have hU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det _).mp  -- U が正則であること, e が全単射 → 表現行列Uは正則
    (LinearMap.isUnit_toMatrix'_iff.mpr ((Module.End.isUnit_iff _).mpr e.bijective))
  have h_inner (u v : Fin 2 → ℂ) : avgInner G u v = ⟪U *ᵥ u, U *ᵥ v⟫ := by
    simp only [U, LinearMap.toMatrix'_mulVec]
    -- 正規直交基底で表示すると、平均内積は座標の標準内積に等しい。
    /- b₀, b₁ は平均内積の正規直交基底, u = a₀b₀ + a₁b₁, v = c₀b₀ + c₁b₁ のとき,
    ⟪u, v⟫_G = ⟪a₀b₀ + a₁b₁, c₀b₀ + c₁b₁⟫_G
    = ⟪a₀b₀, c₀b₀⟫_G + ⟪a₀b₀, c₁b₁⟫_G + ⟪a₁b₁, c₀b₀⟫_G + ⟪a₁b₁, c₁b₁⟫_G
    = a₀ * conj(c₀) * ⟪b₀, b₀⟫_G + a₀ * conj(c₁) * ⟪b₀, b₁⟫_G + a₁ * conj(c₀) * ⟪b₁, b₀⟫_G + a₁ * conj(c₁) * ⟪b₁, b₁⟫_G
    = a₀ * conj(c₀) + a₁ * conj(c₁) = ⟪(a₀, a₁), (c₀, c₁)⟫ = ⟪Uu, Uv⟫ -/
    have coords {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (basis : OrthonormalBasis (Fin 2) ℂ E) (x y : E) :
        inner ℂ y x = ⟪basis.toBasis.equivFun x, basis.toBasis.equivFun y⟫ := by
      rw [basis.coe_toBasis_repr]
      exact (basis.repr.inner_map_map y x).symm
    exact coords b u v
  exact ⟨GeneralLinearGroup.mk'' U hU, h_inner⟩


/-- 命題10で U をスカラー倍して得た Q は、U と同じ共役作用を与える。 -/
lemma prop10_conj_eq (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : IsUnit U.det)
    (c : ℂ) (Q g : SL(2, ℂ)) (hQ : Q.val = c • U) :
    (Q * g * Q⁻¹).val = U * g.val * U⁻¹ := by
  have h : Q.val * g.val = (U * g.val * U⁻¹) * Q.val := by
    rw [hQ, Matrix.smul_mul, Matrix.mul_smul, mul_assoc (U * g.val),
      Matrix.nonsing_inv_mul U hU, mul_one]
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul Q g, h, mul_assoc,
    ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one, mul_one]

/-- 命題10。平均内積の不変性を正規直交基底の座標で表すと、共役行列は標準内積を保つ。 -/
theorem prop10 : ∃ Q : SL(2, ℂ), ∀ g ∈ G, (Q * g * Q⁻¹).val ∈ SU 2 := by
  --  let := Fintype.ofFinite G  -- Finite → Fintype
  obtain ⟨U, hU, h_inner⟩ := exists_matrix_of_avgInner G  -- 平均内積を標準内積に移す正則行列 U
  -- Q = cU, c² = det(U)⁻¹, det(Q) = 1, Q ∈ SL(2, ℂ)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq U.det⁻¹ zero_lt_two
  let Q : SL(2, ℂ) := ⟨c • U, by
    rw [Matrix.det_smul, Fintype.card_fin, hc, inv_mul_cancel₀ hU.ne_zero]⟩
  refine ⟨Q, ?_⟩
  intro g hg
  apply mem_specialUnitaryGroup_iff.mpr
  refine ⟨?_, (Q * g * Q⁻¹).property⟩
  -- change Q.val * g.val * Q⁻¹.val ∈ Matrix.unitaryGroup (Fin 2) ℂ
  have heq : (Q * g * Q⁻¹).val = (U * g.val * U⁻¹) := by
    have h : Q.val * g.val = (U * g.val * U⁻¹) * Q.val := by
      rw [show Q.val = c • U from rfl]
      -- change (c • U) * g.val = (U * g.val * U⁻¹) * (c • U)
      rw [Matrix.smul_mul, Matrix.mul_smul, mul_assoc (U * g.val), Matrix.nonsing_inv_mul U hU, mul_one]
    repeat rw [SpecialLinearGroup.coe_mul]
    rw [h, mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one, mul_one]
  rw [heq]
  apply (mem_unitaryGroup_iff_preserves_inner _).mpr
  intro x y
  have hp : ∀ u v : Fin 2 → ℂ,
      ⟪U *ᵥ g *ᵥ u, U *ᵥ g *ᵥ v⟫ = ⟪U *ᵥ u, U *ᵥ v⟫ := by
    intro u v
    have h := avgInner_invariant G ⟨g, hg⟩ u v
    rw [h_inner, h_inner u v] at h
    exact h
  specialize hp (U⁻¹ *ᵥ x) (U⁻¹ *ᵥ y)  -- hp に u = U⁻¹ * x, v = U⁻¹ * y を代入
  simp only [mulVec_mulVec, ← mul_assoc, mul_nonsing_inv U hU, one_mulVec] at hp
  exact hp


/-- 命題10の一般線形群版。平均内積の基底変換で G の全要素を同時に共役する。 -/
theorem prop10' : ∃ Q : GL (Fin 2) ℂ, ∀ g ∈ G, (Q * toGL g * Q⁻¹).val ∈ SU 2 := by
  obtain ⟨U, h_inner⟩ := exists_matrix_of_avgInner' G
  let A : Matrix (Fin 2) (Fin 2) ℂ := U.val
  have hA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp U.isUnit
  change ∀ u v, ⟪u, v⟫_G = ⟪A *ᵥ u, A *ᵥ v⟫ at h_inner
  refine ⟨U, ?_⟩
  intro g hg
  rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_inv]
  change A * g.val * A⁻¹ ∈ SU 2
  apply mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply (mem_unitaryGroup_iff_preserves_inner _).mpr
    intro x y
    have h := avgInner_invariant G ⟨g, hg⟩ (A⁻¹ *ᵥ x) (A⁻¹ *ᵥ y)
    rw [h_inner, h_inner (A⁻¹ *ᵥ x) (A⁻¹ *ᵥ y)] at h
    simpa only [mulVec_mulVec, ← mul_assoc, mul_nonsing_inv A hA, one_mulVec] using h
  · rw [det_mul, det_mul, g.property, mul_one, ← det_mul, mul_nonsing_inv A hA, det_one]



end
