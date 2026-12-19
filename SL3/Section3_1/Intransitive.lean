import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import SL3.Common.Basic

/-! §3.1 pp.34–36. 定義19の分割を 1+1+1 または 1+2 の順に並べる。 -/
open Matrix
open scoped MatrixGroups
noncomputable section

-- 全元が対角行列であるという A 型の条件を定める。
def sl3TypeA (G : Subgroup SL3C) : Prop :=
  ∀ g ∈ G, ∃ a b c : ℂ, g.val = !![a,0,0;0,b,0;0,0,c]

-- A 型の部分群の任意の二元は可換である。
theorem sl3TypeA_abelian {G : Subgroup SL3C} (ha : sl3TypeA G) :
    ∀ g ∈ G, ∀ h ∈ G, g * h = h * g := by
  intro g hg h hh
  obtain ⟨a,b,c,e⟩ := ha g hg
  obtain ⟨d,f,k,u⟩ := ha h hh
  apply Subtype.ext
  change g.val * h.val = h.val * g.val
  rw [e,u]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, mul_comm]

-- 2次行列の左上に行列式の逆数を補って3次ブロック行列を作る。
def sl3Block (A : Matrix (Fin 2) (Fin 2) ℂ) : Mat3C :=
  !![A.det⁻¹,0,0;0,A 0 0,A 0 1;0,A 1 0,A 1 1]

/-- p.35 の GL(2,ℂ) → SL(3,ℂ). -/
def sl3Embed : (GeneralLinearGroup (Fin 2) ℂ) →* SL3C where
  toFun A := ⟨sl3Block A.val, by
    have h := inv_mul_cancel₀ (GeneralLinearGroup.det_ne_zero A)
    simp only [det_fin_two] at h
    simp [sl3Block, det_fin_three, det_fin_two]
    linear_combination h⟩
  map_one' := by
    apply Subtype.ext
    change sl3Block 1 = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl3Block]
  map_mul' A B := by
    apply Subtype.ext
    change sl3Block (A.val * B.val) = sl3Block A.val * sl3Block B.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl3Block, det_mul, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm]

-- GL(2, ℂ) のブロック埋め込みが単射であることを示す。
theorem sl3Embed_injective : Function.Injective sl3Embed := by
  intro A B h
  have e : sl3Block A.val = sl3Block B.val := congrArg Subtype.val h
  apply Units.ext
  ext i j
  have he := congrFun (congrFun e i.succ) j.succ
  fin_cases i <;> fin_cases j <;> exact he

-- GL(2, ℂ) の有限部分群のブロック埋め込みによる像を B 型とする。
def sl3TypeB (G : Subgroup SL3C) : Prop :=
  ∃ H : Subgroup (GeneralLinearGroup (Fin 2) ℂ), Finite H ∧ H.map sl3Embed = G

-- すべての行列が共通の 1 次と 2 次のブロックに分かれる条件を定める。
def sl3Split12 (G : Subgroup SL3C) : Prop :=
  ∀ g ∈ G, ∃ e a b c d : ℂ, g.val = !![e,0,0;0,a,b;0,c,d]

-- 1 次と 2 次にブロック分解された有限部分群は B 型になる。
theorem sl3Split12_typeB (G : Subgroup SL3C) [Finite G] (h : sl3Split12 G) :
    sl3TypeB G := by
  let H := G.comap sl3Embed
  have hf : Finite H := Finite.of_injective
    (fun x : H => (⟨sl3Embed x.val,x.property⟩ : G))
    (fun _ _ e => Subtype.ext (sl3Embed_injective (congrArg Subtype.val e)))
  refine ⟨H,hf,le_antisymm (Subgroup.map_le_iff_le_comap.mpr le_rfl) ?_⟩
  intro g hg
  obtain ⟨e,a,b,c,d,eq⟩ := h g hg
  have hd := g.property
  rw [eq] at hd
  simp [det_fin_three] at hd
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![a,b;c,d]
  have hA : e * A.det = 1 := by
    simp [A,det_fin_two]
    linear_combination hd
  let B := GeneralLinearGroup.mkOfDetNeZero A (right_ne_zero_of_mul_eq_one hA)
  have he : sl3Embed B = g := by
    apply Subtype.ext
    change sl3Block A = g.val
    rw [eq,sl3Block,← eq_inv_of_mul_eq_one_left hA]
    rfl
  exact ⟨B,show sl3Embed B ∈ G from he.symm ▸ hg,he⟩

-- 基底を選んで対角形または 1 次と 2 次のブロック形にできることを表す。
def sl3Intransitive (G : Subgroup SL3C) :=
  sl3UpToBasis G (fun K => sl3TypeA K ∨ sl3Split12 K)

-- 有限非推移群を基底変換によって A 型または B 型に移す。
theorem sl3Section31 (G : Subgroup SL3C) [Finite G] (h : sl3Intransitive G) :
    sl3UpToBasis G (fun K => sl3TypeA K ∨ sl3TypeB K) := by
  obtain ⟨P,hP⟩ := h
  have : Finite (sl3Conjugate G P) := by
    exact Set.finite_coe_iff.mpr ((Set.toFinite (G : Set SL3C)).image (MulAut.conj P).toMonoidHom)
  exact ⟨P,hP.imp_right (sl3Split12_typeB _)⟩

end
