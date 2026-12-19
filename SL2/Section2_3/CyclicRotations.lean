import SL2.Common.Generators
import SL2.Common.CircleMaps

/-! # §2.3　対角巡回群と X 軸まわりの巡回回転群 -/

open Matrix Complex Real MatrixGroups SpecialLinearGroup

noncomputable section

/-! ### The diagonal cyclic subgroup of SL(2, ℂ) -/

-- {I₂, -I₂} が SL(2, ℂ) の部分群
def sl_cyclic : Subgroup SL(2, ℂ) where
  carrier := {I₂, minusI₂}         -- {I₂, -I₂} が SL(2, ℂ) の部分群であること

  one_mem' := by left; rfl         -- 単位元が含まれること

  mul_mem' := by
    change ∀ {a b}, (a = 1 ∨ a = minusI₂) → (b = 1 ∨ b = minusI₂) →
      a * b = 1 ∨ a * b = minusI₂
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [← inv_eq_iff_mul_eq_one, aux]
  inv_mem' := by
    change ∀ {a}, (a = 1 ∨ a = minusI₂) → a⁻¹ = 1 ∨ a⁻¹ = minusI₂
    rintro a (rfl | rfl) <;> simp [aux]

variable (n : ℕ)

-- M で生成される部分群の元全体を集合として定める。
def cyclicSet : Set (SL(2, ℂ)) := Subgroup.closure {M n}

-- M の生成する部分群を単元集合の生成閉包で定める。
def cyclic_subgroup' : Subgroup SL(2, ℂ) := Subgroup.closure {M n}

-- M による生成閉包が M の整数冪全体と一致することを示す。
lemma cyclic_eq_zpowers : cyclicSet n = Subgroup.zpowers (M n) := by
  rw [cyclicSet, ← Subgroup.zpowers_eq_closure]

-- M の整数冪からなる標準巡回部分群を定める。
def cyclicSubgroup : Subgroup SL(2, ℂ) := Subgroup.zpowers (M n)

-- 原始 n 乗根の 1 乗から n−1 乗までは 1 にならない。
lemma pow_ne_one (k : ℕ) (hk : 0 < k ∧ k < n) (hlt : 1 < n) : ε n ^ k ≠ 1 := by
  have hroot : IsPrimitiveRoot (ε n) n := Complex.isPrimitiveRoot_exp n (by omega)
  exact fun h => Nat.not_dvd_of_pos_of_lt hk.1 hk.2 ((hroot.pow_eq_one_iff_dvd k).mp h)

-- 任意の正の位数を持つ巡回部分群が SL(2, ℂ) に存在する。
theorem finite_cyclic_subgroup_exists (hn : n ≠ 0) :
    ∃ G : Subgroup SL(2, ℂ), Finite G ∧ IsCyclic G ∧ Nat.card G = n := by
  have hcard : Nat.card (cyclicSubgroup n) = n :=
    (Nat.card_zpowers (M n)).trans (orderOf_M n hn)
  exact ⟨cyclicSubgroup n, Nat.finite_of_card_ne_zero (hcard.trans_ne hn),
    Subgroup.isCyclic_zpowers _, hcard⟩

/-! ### Generalities on cyclic subgroups -/

-- 位数 n の元が生成する部分群を指数 1 から n までの冪で表す。
lemma zpowers_eq_pow_Icc {Γ : Type*} [Group Γ] (g : Γ) {n : ℕ} (hn : 0 < n)
    (h : orderOf g = n) :
    (Subgroup.zpowers g : Set Γ) = {x | ∃ k ∈ Finset.Icc 1 n, x = g ^ k} := by
  ext x
  classical
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Finset.mem_Icc]
  rw [(orderOf_pos_iff.mp (h ▸ hn)).mem_zpowers_iff_mem_range_orderOf, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_range, h] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨n, ⟨hn, le_rfl⟩, by rw [pow_zero, ← h, pow_orderOf_eq_one]⟩
    · exact ⟨k, ⟨hk0, hk.le⟩, rfl⟩
  · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
    rcases hk2.lt_or_eq with hk | rfl
    · exact ⟨k, by rw [Finset.mem_range, h]; exact hk, rfl⟩
    · exact ⟨0, by rw [Finset.mem_range, h]; exact hn, by rw [pow_zero, ← h, pow_orderOf_eq_one]⟩

-- 位数 n の元の整数冪からなる群と ℤ/nℤ の同型を得る。
lemma zpowers_mulEquiv_zmod {Γ : Type*} [Group Γ] (g : Γ) {n : ℕ} (h : orderOf g = n) :
    Nonempty (Subgroup.zpowers g ≃* Multiplicative (ZMod n)) := by
  subst h
  rw [← Nat.card_zpowers]
  exact ⟨(zmodCyclicMulEquiv inferInstance).symm⟩

/-! ### The primitive `n`-th root of unity `ε = exp (2πi/n)` -/

/-- `ε` as a point of the unit circle. -/
def epsC (n : ℕ) : Circle := Circle.exp (2 * π / n)

-- 単位円上の標準元を複素数と見ると原始 n 乗根 εₙ になる。
lemma coe_epsC (n : ℕ) : (epsC n : ℂ) = epsilon n := by
  rw [epsC, Circle.coe_exp, epsilon, ε]
  congr 1
  push_cast
  ring

-- 単位円の元が原始 n 乗根ならその位数は n である。
lemma orderOf_circle {z : Circle} {n : ℕ} (hz : IsPrimitiveRoot (z : ℂ) n) : orderOf z = n := by
  rw [← orderOf_injective Circle.coeHom Circle.coe_injective z]
  exact hz.eq_orderOf.symm

-- 正の n に対して単位円上の標準生成元の位数は n である。
lemma orderOf_epsC {n : ℕ} (hn : n ≠ 0) : orderOf (epsC n) = n :=
  orderOf_circle (by rw [coe_epsC]; exact isPrimitiveRoot_epsilon hn)

-- 単位円上の標準元の k 乗を偏角 2kπ/n の余弦と正弦で表す。
lemma coe_epsC_pow (n k : ℕ) :
    ((epsC n ^ k : Circle) : ℂ) = ⟨Real.cos (2 * k * π / n), Real.sin (2 * k * π / n)⟩ := by
  rw [Circle.coe_pow, epsC, Circle.coe_exp, ← Complex.exp_nat_mul]
  have : (k : ℂ) * (((2 * π / n : ℝ)) * I) = ((2 * k * π / n : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
  · rw [Complex.exp_ofReal_mul_I_im]

/-- Any primitive `n`-th root of unity on the circle generates the same subgroup as `ε`. -/
lemma circle_zpowers_eq {n : ℕ} (hn : n ≠ 0) {z : Circle} (hz : IsPrimitiveRoot (z : ℂ) n) :
    Subgroup.zpowers z = Subgroup.zpowers (epsC n) := by
  have : NeZero n := ⟨hn⟩
  have hε : IsPrimitiveRoot (epsC n : ℂ) n := by
    rw [coe_epsC]; exact isPrimitiveRoot_epsilon hn
  obtain ⟨i, -, hi⟩ := hε.eq_pow_of_pow_eq_one hz.pow_eq_one
  have hle : Subgroup.zpowers z ≤ Subgroup.zpowers (epsC n) := by
    rw [Subgroup.zpowers_le]
    refine ⟨i, ?_⟩
    apply Circle.ext
    simp [hi]
  have : Finite (Subgroup.zpowers (epsC n)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, orderOf_circle hε]; exact hn)
  apply Subgroup.eq_of_le_of_card_ge hle
  rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_circle hz, orderOf_circle hε]

/-! ### The rotation group `Ḡ` in `SO(3)` -/

-- X 軸回転行列が SO(3) に属することを示す。
lemma rotX_mem (θ : ℝ) : rotX θ ∈ SO 3 := by
  rw [← rotXMat_exp]; exact rotXMat_mem _

/-- The rotation about the `X`-axis through `θ`, as an element of `SO(3)`. -/
def rotSO3 (θ : ℝ) : SO 3 := ⟨rotX θ, rotX_mem θ⟩

-- 角度による回転の定義を単位円からの準同型で書き直す。
lemma rotSO3_eq_rotHom (θ : ℝ) : rotSO3 θ = rotHom (Circle.exp θ) :=
  Subtype.ext (rotXMat_exp θ).symm

-- 同じ X 軸のまわりの回転の積では回転角が加算される。
lemma rotX_mul (a b : ℝ) : rotX a * rotX b = rotX (a + b) := by
  rw [← rotXMat_exp, ← rotXMat_exp, ← rotXMat_exp, Circle.exp_add]
  exact (congrArg Subtype.val (map_mul rotHom (Circle.exp a) (Circle.exp b))).symm

-- X 軸回転の k 乗は角度を k 倍した回転に等しい。
lemma rotX_pow (θ : ℝ) (k : ℕ) : rotX θ ^ k = rotX (k * θ) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [rotX]
  | succ k ih => rw [pow_succ, ih, rotX_mul]; push_cast; ring_nf

/-- The rotation `ḡ` about the `X`-axis through `2π/n` (as in the text). -/
abbrev gbar (n : ℕ) : SO 3 := rotSO3 (2 * π / n)

/-- The cyclic rotation group `Ḡ = ⟨ḡ⟩ ⊆ SO(3)`. -/
def Gbar (n : ℕ) : Subgroup (SO 3) := Subgroup.zpowers (gbar n)

-- 標準回転生成元を単位円上の標準元の像で表す。
lemma gbar_eq_rotHom (n : ℕ) : gbar n = rotHom (epsC n) := rotSO3_eq_rotHom _

-- 標準回転生成元の位数が n になることを示す。
lemma orderOf_gbar {n : ℕ} (hn : n ≠ 0) : orderOf (gbar n) = n := by
  rw [gbar_eq_rotHom, orderOf_injective rotHom rotHom_injective, orderOf_epsC hn]

/-- `Ḡ = { ḡᵏ : k = 1, …, n }` where `ḡᵏ` is the rotation through `2kπ/n`. -/
theorem Gbar_eq {n : ℕ} (hn : 0 < n) :
    (Gbar n : Set (SO 3)) =
      {g : SO 3 | ∃ k ∈ Finset.Icc 1 n, (g : Matrix (Fin 3) (Fin 3) ℝ) = rotX (2 * π / n) ^ k} := by
  rw [Gbar, zpowers_eq_pow_Icc _ hn (orderOf_gbar hn.ne')]
  ext g
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, by simp [rotSO3]⟩
  · rintro ⟨k, hk, h⟩; exact ⟨k, hk, Subtype.ext (by simp [rotSO3, h])⟩

-- 標準巡回回転群 Gbar n の位数は n である。
theorem card_Gbar {n : ℕ} (hn : n ≠ 0) : Nat.card (Gbar n) = n := by
  rw [Gbar, Nat.card_zpowers, orderOf_gbar hn]

-- Gbar n が巡回群であることを示す。
theorem Gbar_cyclic (n : ℕ) : IsCyclic (Gbar n) := Subgroup.isCyclic_zpowers _

-- 標準巡回回転群と ℤ/nℤ の乗法表記との同型を得る。
theorem Gbar_mulEquiv_zmod {n : ℕ} (hn : n ≠ 0) :
    Nonempty (Gbar n ≃* Multiplicative (ZMod n)) :=
  zpowers_mulEquiv_zmod _ (orderOf_gbar hn)

/-! ### The conditions on the angles in Step 2 -/

/-- `g₂ = I₃ ⇔ cos 2θ₂ = 1, sin 2θ₂ = 0`. -/
theorem rotZ_eq_one_iff (θ : ℝ) :
    rotZ (2 * θ) = 1 ↔ Real.cos (2 * θ) = 1 ∧ Real.sin (2 * θ) = 0 := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [rotZ] at h00 h01
    exact ⟨h00, h01⟩
  · rintro ⟨hc, hs⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotZ, hc, hs]

/-- If `cos 2θ₂ = 1` and `sin 2θ₂ = 0`, then `g₂ = ± I₂`
(and `g₂ = I₂` for the choice `θ₂ = 0` made in the text). -/
theorem g2_eq_one_or_neg_one (θ : ℝ) (hc : Real.cos (2 * θ) = 1) :
    g2 θ = 1 ∨ g2 θ = -1 := by
  rw [Real.cos_two_mul] at hc
  have hs : Real.sin θ = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hc' : (Real.cos θ - 1) * (Real.cos θ + 1) = 0 := by linear_combination hc / 2
  rcases mul_eq_zero.mp hc' with h | h
  · left
    have : Real.cos θ = 1 := by linarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [g2, this, hs]
  · right
    have : Real.cos θ = -1 := by linarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [g2, this, hs]

-- 角度零で中間因子 g₂ は単位行列になる。
theorem g2_zero : g2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g2]

/-- `diag(γ, γ̄) · diag(δ, δ̄) = diag(γδ, \overline{γδ})`. -/
theorem diag_mul_diag (γ δ : ℂ) :
    !![γ, 0; 0, (starRingEnd ℂ) γ] * !![δ, 0; 0, (starRingEnd ℂ) δ] =
      !![γ * δ, 0; 0, (starRingEnd ℂ) (γ * δ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

-- 2次対角行列の冪を各対角成分の冪で表す。
lemma diag_pow (a b : ℂ) (k : ℕ) : !![a, 0; 0, b] ^ k = !![a ^ k, 0; 0, b ^ k] := by
  have h : ∀ x y : ℂ, !![x, 0; 0, y] = Matrix.diagonal ![x, y] := by
    intro x y; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h, h, Matrix.diagonal_pow]
  congr 1
  ext i; fin_cases i <;> simp

/-- `g = diag(a, a⁻¹)` satisfies `gⁿ = I₂` iff `aⁿ = 1`. -/
theorem diag_pow_eq_one_iff (a : ℂ) (n : ℕ) :
    !![a, 0; 0, a⁻¹] ^ n = 1 ↔ a ^ n = 1 := by
  rw [diag_pow]
  constructor
  · intro h; simpa using congrFun (congrFun h 0) 0
  · intro h
    ext i j; fin_cases i <;> fin_cases j <;> simp [h, inv_pow]

/-- Likewise `ḡⁿ = I₃` iff `cos nθ = 1` (rotation through `θ` about the `X`-axis). -/
theorem rotX_pow_eq_one_iff (θ : ℝ) (n : ℕ) :
    rotX θ ^ n = 1 ↔ Real.cos (n * θ) = 1 := by
  rw [rotX_pow]
  constructor
  · intro h; simpa [rotX] using congrFun (congrFun h 1) 1
  · intro h
    have hs : Real.sin (n * θ) = 0 := by nlinarith [Real.sin_sq_add_cos_sq (n * θ)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotX, h, hs]

end
