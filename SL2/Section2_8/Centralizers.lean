import SL2.Section2_1.Involutions

/-! # §2.8 Jordan の分類　非スカラー元の中心化群と対角部分群の正規化群 -/

open MatrixGroups Matrix MulAction Quaternion

noncomputable section

/-! ## 1. 非スカラー元を共有する可換部分群 -/

-- Jordan の議論で使う SL(2, ℂ) の略記を定める。
abbrev JordanSL := SL(2, ℂ)

/-- 非スカラー性。行列式が 1 なのでスカラー行列は ±I₂ のみ。 -/
def jordanRegular (g : JordanSL) : Prop := g ≠ 1 ∧ g ≠ -1

-- 行列式 1 のスカラー行列は ±I₂ に限る。
theorem jordan_scalar (g : JordanSL) (hb : g.val 0 1 = 0) (hc : g.val 1 0 = 0)
    (ha : g.val 0 0 = g.val 1 1) : g = 1 ∨ g = -1 := by
  have h : g.val.det = 1 := g.property
  rw [det_fin_two,hb,hc,ha,zero_mul,sub_zero,← sq] at h
  rcases sq_eq_one_iff.mp h with h | h
  · left; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [hb,hc,ha,h]
  · right; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [hb,hc,ha,h]

/-- 2次行列の可換条件を上三角、下三角、対角差の3成分で書く。 -/
theorem jordan_commute_iff (g x : JordanSL) :
    Commute g x ↔
    (g.val 0 0 - g.val 1 1) * x.val 0 1 = g.val 0 1 * (x.val 0 0 - x.val 1 1) ∧
    (g.val 0 0 - g.val 1 1) * x.val 1 0 = g.val 1 0 * (x.val 0 0 - x.val 1 1) ∧
    g.val 0 1 * x.val 1 0 = g.val 1 0 * x.val 0 1 := by
  change g*x = x*g ↔ _
  rw [show g*x = x*g ↔ (g*x).val = (x*g).val from ⟨congrArg (fun z : JordanSL => z.val),Subtype.ext⟩, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
  constructor
  · intro h
    have e (i j : Fin 2) := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply,Fin.sum_univ_two] at e
    exact ⟨by linear_combination e 0 1, by linear_combination -e 1 0,
      by linear_combination e 0 0⟩
  · rintro ⟨h,k,l⟩
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num
    · linear_combination l
    · linear_combination h
    · linear_combination -k
    · linear_combination -l

-- 非零の三つ組に平行な二つの三つ組の成分が満たす交差積の等式を示す。
theorem jordan_parallel {a b c r s t u v w : ℂ}
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hx : a*s = b*r ∧ a*t = c*r ∧ b*t = c*s)
    (hy : a*v = b*u ∧ a*w = c*u ∧ b*w = c*v) :
    r*v = s*u ∧ r*w = t*u ∧ s*w = t*v := by
  obtain ⟨h,k,l⟩ := hx
  obtain ⟨h',k',l'⟩ := hy
  rcases hn with ha | hb | hc
  · refine ⟨mul_left_cancel₀ ha ?_,mul_left_cancel₀ ha ?_,mul_left_cancel₀ ha ?_⟩
    · linear_combination r*h' - u*h
    · linear_combination r*k' - u*k
    · linear_combination w*h - v*k + r*l'
  · refine ⟨mul_left_cancel₀ hb ?_,mul_left_cancel₀ hb ?_,mul_left_cancel₀ hb ?_⟩
    · linear_combination s*h' - v*h
    · linear_combination -w*h - u*l + s*k'
    · linear_combination s*l' - v*l
  · refine ⟨mul_left_cancel₀ hc ?_,mul_left_cancel₀ hc ?_,mul_left_cancel₀ hc ?_⟩
    · linear_combination -v*k + u*l + t*h'
    · linear_combination t*k' - w*k
    · linear_combination t*l' - w*l

/-- Step 1 は有限性を仮定しなくても成立する。 -/
theorem jordan_step1 {g x y : JordanSL} (hg : jordanRegular g)
    (hx : Commute g x) (hy : Commute g y) : Commute x y := by
  rw [jordan_commute_iff] at hx hy ⊢
  refine jordan_parallel ?_ hx hy
  by_contra! h
  exact (jordan_scalar g h.2.1 h.2.2 (sub_eq_zero.mp h.1)).elim hg.1 hg.2

-- 非スカラー元を共有する二つの可換部分群が生成する群は可換である。
theorem jordan_abelian_join (A B : Subgroup JordanSL) [IsMulCommutative A]
    [IsMulCommutative B] {g : JordanSL} (hg : jordanRegular g) (ha : g ∈ A) (hb : g ∈ B) :
    IsMulCommutative ↥(A ⊔ B : Subgroup JordanSL) := by
  have hl : A ⊔ B ≤ Subgroup.centralizer {g} := by
    exact sup_le (fun _ hx => Subgroup.mem_centralizer_iff.mpr (by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact Subgroup.le_centralizer A hx g ha))
      (fun _ hy => Subgroup.mem_centralizer_iff.mpr (by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact Subgroup.le_centralizer B hy g hb))
  exact ⟨⟨fun x y => Subtype.ext (jordan_step1 hg
    (Subgroup.mem_centralizer_singleton_iff.mp (hl x.property)).symm
    (Subgroup.mem_centralizer_singleton_iff.mp (hl y.property)).symm).eq⟩⟩

/-! ## 2. 対角部分群を正規化する元 -/

-- 非対角成分がともに零であることを対角性の条件とする。
def jordanDiagonal (g : JordanSL) := g.val 0 1 = 0 ∧ g.val 1 0 = 0

-- 対角部分群を正規化する行列がその部分群のある元と可換でなければ、対角成分はともに零である。
theorem jordan_step2 (K : Subgroup JordanSL) (hd : ∀ x ∈ K, jordanDiagonal x)
    {g : JordanSL} (hn : g ∈ Subgroup.normalizer K)
    (h : ∃ x ∈ K, ¬ Commute g x) : g.val 0 0 = 0 ∧ g.val 1 1 = 0 := by
  obtain ⟨x,hx,hne⟩ := h
  let y := g*x*g⁻¹
  obtain ⟨h1,h2⟩ := hd x hx
  obtain ⟨h3,h4⟩ := hd y ((Subgroup.mem_normalizer_iff.mp hn x).mp hx)
  have he : g*x = y*g := by simp [y]
  have hk : x ≠ y := fun e => hne (he.trans (congrArg (· * g) e.symm))
  have hd1 : x.val 0 0 * x.val 1 1 = 1 := by
    simpa only [det_fin_two,h1,zero_mul,sub_zero] using (show x.val.det = 1 from x.property)
  have hd2 : y.val 0 0 * y.val 1 1 = 1 := by
    simpa only [det_fin_two,h3,zero_mul,sub_zero] using (show y.val.det = 1 from y.property)
  have hxy : x.val 0 0 ≠ y.val 0 0 ∧ x.val 1 1 ≠ y.val 1 1 := by
    have hm (a : x.val 0 0 = y.val 0 0) (b : x.val 1 1 = y.val 1 1) : False := by
      apply hk; apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [a,b,h1,h2,h3,h4]
    constructor
    · intro a
      rw [a] at hd1
      exact hm a (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hd2) (hd1.trans hd2.symm))
    · intro b
      rw [b] at hd1
      exact hm (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hd2) (hd1.trans hd2.symm)) b
  have hentry (i : Fin 2) := congrArg (fun a : JordanSL => a.val i i) he
  have e := hentry 0
  have f := hentry 1
  simp [Matrix.mul_apply,Fin.sum_univ_two,h1,h2,h3,h4] at e f
  exact ⟨by by_contra hz; exact hxy.1 (mul_left_cancel₀ hz (e.trans (mul_comm _ _))),
    by by_contra hz; exact hxy.2 (mul_left_cancel₀ hz (f.trans (mul_comm _ _)))⟩

end
