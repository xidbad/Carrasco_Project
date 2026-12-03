import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # 第2章で共通に使う群

定義1の特殊線形群には `open scoped MatrixGroups` で使える mathlib の記法
`SL(2, ℂ)` を用いる。以下の略記で、複素特殊ユニタリ群、実特殊直交群、
単位四元数群を表す。
-/

/-- 複素特殊ユニタリ群。第2章では `SU 2` を使う。 -/
abbrev SU (n : ℕ) := Matrix.specialUnitaryGroup (Fin n) ℂ

/-- 実四元数のうちノルムが 1 のものからなる乗法群。 -/
abbrev U : Submonoid (Quaternion ℝ) := unitary (Quaternion ℝ)

/-- 実特殊直交群。定義14の回転群は `SO 3`。 -/
abbrev SO (n : ℕ) := Matrix.specialOrthogonalGroup (Fin n) ℝ
