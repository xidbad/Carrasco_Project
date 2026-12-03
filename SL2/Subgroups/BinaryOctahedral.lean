import SL2.Subgroups.Generators

/-! Carrasco §2.6. 二項八面体群の生成行列と部分群。 -/

open MatrixGroups Matrix Complex SpecialLinearGroup

noncomputable section

-- 八面体群特有の生成元 (1+i)/√2 に相当する行列
def C : SL(2, ℂ) :=
  let M : Matrix (Fin 2) (Fin 2) ℂ := ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • !![(1 + I), 0; 0, (1 - I)]
  ⟨M, by simp [M]; ring_nf; rw [I_sq]; norm_num; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩

/-- 二項八面体群を生成行列から定める。 -/
def BO48_subgroup : Subgroup SL(2, ℂ) := Subgroup.closure {j, B, C}

def BO48 : Set SL(2, ℂ) := BO48_subgroup

end
