import SL3.Common.RootsOfUnity
import SL3.«Section3.1».Intransitive

/-! §3.1.2 pp.35–36. 先に右下の 2×2 行列を指定し、sl3Embed で持ち上げる。 -/
open Matrix Complex
noncomputable section
abbrev SL3BlockGL := GeneralLinearGroup (Fin 2) ℂ

def sl3Diag2 (z : ℂ) (h : z ≠ 0) : SL3BlockGL :=
  GeneralLinearGroup.mkOfDetNeZero !![z,0;0,z⁻¹] (by simp [det_fin_two,h])

def sl3RootDiag2 (n : ℕ) := sl3Diag2 (sl3Root n) (Complex.exp_ne_zero _)

def sl3Scalar2 (n : ℕ) : SL3BlockGL :=
  GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (sl3Root n) (Complex.exp_ne_zero _))

def sl3J2 : SL3BlockGL :=
  GeneralLinearGroup.mkOfDetNeZero !![0,1;-1,0] (by simp [det_fin_two])

def sl3Tetra2 : SL3BlockGL :=
  GeneralLinearGroup.mkOfDetNeZero ((1/2 : ℂ) • !![1+I,-1+I;1+I,1-I]) (by
    suffices (det ((1/2 : ℂ) • !![1+I,-1+I;1+I,1-I])) = 1 by rw [this]; exact one_ne_zero
    simp [det_fin_two]; linear_combination -I_sq/2)

def sl3Icosa2 : SL3BlockGL :=
  let z := sl3Root 5
  let a := -z + z^4
  let b := z^2 - z^3
  GeneralLinearGroup.mkOfDetNeZero ((Real.sqrt 5 : ℂ)⁻¹ • !![a,b;b,-a]) (by
    have e : -a^2-b^2 = 5 := by
      unfold a b z
      grind [sl3Root5_pow,sl3Five_sq,sl3FifthSum]
    rw [det_smul,Fintype.card_fin,inv_pow,sl3Five_sq]
    have d : det (!![a,b;b,-a] : Matrix (Fin 2) (Fin 2) ℂ) = 5 := by
      simp [det_fin_two]; linear_combination e
    rw [d]; norm_num)

/-- 原文のパラメータ条件を持つ4系列。 -/
inductive SL3BlockFamily
  | dihedral (n q : ℕ) (h : 1 < q) (lt : q < n) (cop : n.Coprime q)
  | tetrahedral (m : ℕ) (odd : Odd m)
  | octahedral (m : ℕ) (cop : m.Coprime 6)
  | icosahedral (m : ℕ) (cop : m.Coprime 30)

def sl3BlockGenerators : SL3BlockFamily → Set SL3BlockGL
  | .dihedral n q _ _ _ =>
    let m := n-q
    if m % 2 = 0 then {sl3RootDiag2 (2*q), sl3Scalar2 (4*m) * sl3J2}
    else {sl3RootDiag2 (2*q), sl3J2, sl3Scalar2 (2*m)}
  | .tetrahedral m _ =>
    let i := sl3Diag2 I I_ne_zero
    if m % 6 = 3 then {i, sl3J2, sl3Tetra2 * sl3Scalar2 (6*m)}
    else {i, sl3J2, sl3Tetra2, sl3Scalar2 (2*m)}
  | .octahedral m _ => {sl3RootDiag2 8, sl3J2, sl3Tetra2, sl3Scalar2 (2*m)}
  | .icosahedral m _ => {sl3J2, sl3RootDiag2 5 ^ 3, sl3Icosa2, sl3Scalar2 (2*m)}

def sl3BlockGroup (f : SL3BlockFamily) :=
  Subgroup.closure (sl3Embed '' sl3BlockGenerators f)

def sl3BlockEquiv (f : SL3BlockFamily) :
    Subgroup.closure (sl3BlockGenerators f) ≃* sl3BlockGroup f := by
  rw [sl3BlockGroup,← MonoidHom.map_closure]
  exact Subgroup.equivMapOfInjective _ sl3Embed sl3Embed_injective

theorem sl3BlockGroup_typeB (f : SL3BlockFamily) [Finite (sl3BlockGroup f)] :
    sl3TypeB (sl3BlockGroup f) :=
  ⟨_,Finite.of_injective _ (sl3BlockEquiv f).injective,MonoidHom.map_closure _ _⟩

end
