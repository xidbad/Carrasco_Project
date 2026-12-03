import SL2.Subgroups.Generators

/-! Carrasco §2.5. 二項四面体群の生成行列と部分群。 -/

open MatrixGroups Matrix Complex SpecialLinearGroup

noncomputable section

def i : SL(2, ℂ) := ⟨!![I, 0; 0, -I], by simp⟩  -- 四元数のi

/-- 二項四面体群を生成行列から定める。 -/
def BT24_subgroup : Subgroup SL(2, ℂ) := Subgroup.closure {i, j, B}

def BT₂₄ : Set SL(2, ℂ) := BT24_subgroup

end
