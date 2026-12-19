import SL3.Section3_4.ScalarTen
import SL3.Section3_4.TenPair

/-! 定理38の p = 5 の場合を、位数6についての仮定なしで導く。 -/
open Matrix Subgroup
noncomputable section

-- 固有値が高々二種類の元は、非スカラーな冪と同じ中心化群を持つ。
theorem sl3ReflectPower {x P y : SL3C} {a b : ℂ} {n : ℕ}
    (d : (P*x*P⁻¹).val = diagonal ![a,a,b]) (ns : x^n ∉ sl3Center)
    (h : x^n*y = y*x^n) : x*y = y*x := by
  let f := MulAut.conj P
  let v : Fin 3 → ℂ := ![a,a,b]
  have dx : (f x).val = diagonal v := d
  have calcEq (z : SL3C) (i j : Fin 3) :
      (f (x^n*z)).val i j = v i ^ n * (f z).val i j ∧
      (f (z*x^n)).val i j = (f z).val i j * v j ^ n := by
    simp only [map_mul,map_pow,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_pow,
      dx,diagonal_pow,diagonal_mul,mul_diagonal,Pi.pow_apply,and_self]
  have diff : a^n ≠ b^n := by
    intro e
    apply ns
    apply mem_center_iff.mpr
    intro z
    apply f.injective
    apply Subtype.ext
    ext i j
    have eq (k : Fin 3) : v k ^ n = b^n := by fin_cases k <;> first | exact e | rfl
    rw [(calcEq z i j).1,(calcEq z i j).2,eq i,eq j,mul_comm]
  apply f.injective
  apply Subtype.ext
  ext i j
  rw [map_mul,map_mul,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,dx,diagonal_mul,mul_diagonal]
  have t := (calcEq y i j).1.symm.trans ((congrArg (fun z => (f z).val i j) h).trans (calcEq y i j).2)
  rw [mul_comm (v i ^ n)] at t
  by_cases z : (f y).val i j = 0
  · rw [z,mul_zero,zero_mul]
  have s := mul_left_cancel₀ z t
  have eq : v i = v j := by
    have cases (k : Fin 3) : v k = a ∨ v k = b := by fin_cases k <;> simp [v]
    rcases cases i with u|u <;> rcases cases j with w|w <;> rw [u,w] at s ⊢
    · exact (diff s).elim
    · exact (diff s.symm).elim
  rw [eq,mul_comm]

-- 位数が3を割らない元はスカラーでない。
theorem sl3NoncentralOrder {x : SL3C} (h : ¬ orderOf x ∣ 3) : x ∉ sl3Center := by
  intro m
  have := sl3FiniteCard sl3Center_card (by decide)
  have t := sl3Center.orderOf_dvd_natCard m
  rw [sl3Center_card] at t
  exact h t

-- 互いに非可換な共役元の生成群をブロック表示し、各冪の非可換性を引き継ぐ。
theorem sl3PowerBlock {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G)
    {n : ℕ} (m : sl3TwoMultipliers G n) (k : ℕ) (ns : ¬ n / n.gcd k ∣ 3)
    (nk : k ≠ 0) :
    ∃ (P : SL3C) (H : Subgroup SL3BlockGL), Finite H ∧ H.map sl3Embed ≤ sl3Conjugate G P ∧
    ∃ X ∈ H, ∃ Y ∈ H, X^n = 1 ∧ Y^n = 1 ∧ (n = 5 → X.val.det ≠ 1) ∧
      ∀ i : ℕ, i ≠ 0 → ¬ n / n.gcd i ∣ 3 → X^i*Y^i ≠ Y^i*X^i := by
  obtain ⟨x,hx,o,A,a,b,d⟩ := m
  have non (i : ℕ) (hi : i ≠ 0) (u : ¬ n / n.gcd i ∣ 3) : x^i ∉ sl3Center :=
    sl3NoncentralOrder (by rw [orderOf_pow' x hi,o]; exact u)
  obtain ⟨u,hu,v,hv,t⟩ := sl3MovingPair hp (G.pow_mem hx k) (non k nk ns)
  let g (w : SL3C) := MulAut.conj w x
  have mem (w : SL3C) (hw : w ∈ G) : g w ∈ G := G.mul_mem (G.mul_mem hw hx) (G.inv_mem hw)
  have diag (w : SL3C) : (A*w⁻¹*g w*(A*w⁻¹)⁻¹).val = diagonal ![a,a,b] := by
    change (A*w⁻¹*(w*x*w⁻¹)*(A*w⁻¹)⁻¹).val = _
    rw [show A*w⁻¹*(w*x*w⁻¹)*(A*w⁻¹)⁻¹ = A*x*A⁻¹ by group,d]
  have neq : g u*g v ≠ g v*g u := by
    intro h
    apply t
    change MulAut.conj u (x^k)*MulAut.conj v (x^k) = MulAut.conj v (x^k)*MulAut.conj u (x^k)
    rw [map_pow,map_pow]
    exact (((show Commute (g u) (g v) from h).pow_left k).pow_right k).eq
  let K := Subgroup.closure ({g u,g v} : Set SL3C)
  have le : K ≤ G := (Subgroup.closure_le _).mpr
    (Set.insert_subset_iff.mpr ⟨mem u hu,Set.singleton_subset_iff.mpr (mem v hv)⟩)
  have : Finite K := Finite.of_injective _ (Subgroup.inclusion_injective le)
  have r : sl3Reducible K := sl3PairLine (diag u) (diag v)
  obtain ⟨P,e⟩ := sl3Section31 K (sl3Theorem34 K r)
  let f := MulAut.conj P
  have mu : f (g u) ∈ sl3Conjugate K P := mem_map_of_mem _ (subset_closure (by simp))
  have mv : f (g v) ∈ sl3Conjugate K P := mem_map_of_mem _ (subset_closure (by simp))
  rcases e with h|⟨H,fin,q⟩
  · exact (neq (f.injective (by rw [map_mul,map_mul]; exact sl3TypeA_abelian h _ mu _ mv))).elim
  rw [← q] at mu mv
  obtain ⟨X,mX,eX⟩ := mu
  obtain ⟨Y,mY,eY⟩ := mv
  have pow (w : SL3C) : g w ^ n = 1 := by
    unfold g
    rw [← map_pow,orderOf_dvd_iff_pow_eq_one.mp o.dvd,map_one]
  refine ⟨P,H,fin,by rw [q]; exact map_mono le,X,mX,Y,mY,?_,?_,?_,?_⟩
  · exact sl3Embed_injective (by rw [map_pow,eX,← map_pow,pow,map_one,map_one])
  · exact sl3Embed_injective (by rw [map_pow,eY,← map_pow,pow,map_one,map_one])
  · intro five eq
    apply sl3FiveNoFixed (o.trans five) d
    rw [← sl3DetShift u,← sl3DetShift P]
    change ((f (g u)).val - 1).det = 0
    rw [← eX]
    change (sl3Block X.val - 1).det = 0
    simp [sl3Block,det_fin_three,eq]
  intro i hi ni eq
  have c (w : SL3C) : g w ^ i ∉ sl3Center := sl3NoncentralOrder (by
    unfold g
    rw [orderOf_pow' _ hi,show orderOf (MulAut.conj w x) = n from
      (orderOf_injective (MulAut.conj w).toMonoidHom (MulAut.conj w).injective x).trans o]
    exact ni)
  have s : g u ^ i * g v ^ i = g v ^ i * g u ^ i := by
    apply f.injective
    rw [map_mul,map_mul,map_pow,map_pow,← eX,← eY,← map_pow,← map_pow,← map_mul,← map_mul,eq]
  exact neq (sl3ReflectPower (diag v) (c v) (sl3ReflectPower (diag u) (c u) s).symm).symm

-- 位数10で固有値が重複する元があれば、4乗と5乗がともに非可換な組が得られてしまう。
theorem sl3NoRepeatedTen {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G) :
    ¬ sl3TwoMultipliers G 10 := by
  intro m
  obtain ⟨_,H,fin,_,X,hX,Y,hY,p,q,_,ne⟩ := sl3PowerBlock hp m 5 (by decide) (by decide)
  exact ne 5 (by decide) (by decide) (sl3TenPair hX hY p q (ne 4 (by decide) (by decide)))

-- 定理38の p = 5 の場合。二項二十面体群から得たスカラー行列は3次で重複固有値をもつ。
theorem sl3Theorem38Five {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G) :
    ¬ sl3TwoMultipliers G 5 := by
  intro m
  obtain ⟨P,H,fin,le,X,hX,Y,hY,p,q,det,ne⟩ := sl3PowerBlock hp m 1 (by decide) (by decide)
  obtain ⟨w,hw,o,c,d⟩ := sl3BlockTen H hX hY p q
    (by simpa using ne 1 (by decide) (by decide)) (det rfl)
  obtain ⟨g,hg,e⟩ := le (mem_map_of_mem sl3Embed hw)
  change MulAut.conj P g = sl3Embed w at e
  have ord : orderOf g = 10 := by
    rw [← orderOf_injective (MulAut.conj P).toMonoidHom (MulAut.conj P).injective g]
    change orderOf (MulAut.conj P g) = 10
    rw [e,orderOf_injective sl3Embed sl3Embed_injective,o]
  have diag : (P*g*P⁻¹).val = diagonal ![w.val.det⁻¹,c,c] := by
    change (MulAut.conj P g).val = _
    rw [e]
    change sl3Block w.val = _
    rw [d]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl3Block]
  exact sl3NoRepeatedTen hp ⟨g,hg,ord,_,_,_,sl3RotateDiagonal diag⟩

-- 位数5または7の元は有限原始群では相異なる三つの固有値をもつ。
theorem sl3Theorem38Primitive {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G)
    (p : ℕ) (m : p ∈ ({5,7} : Set ℕ)) : ¬ sl3TwoMultipliers G p := by
  rcases (show p = 5 ∨ p = 7 by simpa using m) with rfl|rfl
  · exact sl3Theorem38Five hp
  exact sl3Theorem38Seven hp
end
