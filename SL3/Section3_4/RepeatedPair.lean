import SL3.Section3_4.LargeBlock
import SL3.Section3_3.MonomialDerived
import SL3.Section3_4.PairLines

/-! 定理38 (p.46)。共役な二元が生成する可約群に定理34と第2章の分類を適用する。 -/
open Subgroup Matrix
noncomputable section

-- 位数6で、平方がスカラーでない場合。3乗は非自明な対合である。
def sl3MixedSix (G : Subgroup SL3C) : Prop :=
  ∃ w ∈ G, orderOf w = 6 ∧ w^2 ∉ sl3Center

theorem sl3BlockSquare {w : SL3BlockGL} (o : orderOf w = 6) (d : w.val.det = 1) :
    (sl3Embed w)^2 ∉ sl3Center := by
  rw [← map_pow]
  intro h
  obtain ⟨i,_,e⟩ := (sl3Example45 _).mp h
  have one : sl3Omega^i = 1 := by
    have u := congrFun (congrFun e 0) 0
    change scalar (Fin 3) (sl3Omega^i) 0 0 = (w.val^2).det⁻¹ at u
    simpa [det_pow,d] using u
  have eq : sl3Embed (w^2) = 1 := Subtype.ext (by rw [← e,one,map_one]; rfl)
  have t := orderOf_dvd_iff_pow_eq_one.mpr (sl3Embed_injective (eq.trans (map_one _).symm))
  rw [o] at t
  contradiction

theorem sl3ReduciblePair {K : Subgroup SL3C} [Finite K] (r : sl3Reducible K)
    {p : ℕ} (hp : p = 5 ∨ p = 7) {x y : SL3C} (a : x ∈ K) (b : y ∈ K)
    (hx : x^p = 1) (hy : y^p = 1) (ne : x*y ≠ y*x) :
    p = 5 ∧ ((x.val - 1).det ≠ 0 → sl3LargeBlock K) ∧ sl3MixedSix K := by
  obtain ⟨P,e⟩ := sl3Section31 K (sl3Theorem34 K r)
  let f := MulAut.conj P
  have u : f x ∈ sl3Conjugate K P := mem_map_of_mem _ a
  have v : f y ∈ sl3Conjugate K P := mem_map_of_mem _ b
  have neq : f x*f y ≠ f y*f x := by rw [← map_mul,← map_mul]; exact fun h => ne (f.injective h)
  rcases e with h|⟨H,fin,t⟩
  · exact (neq (sl3TypeA_abelian h _ u _ v)).elim
  rw [← t] at u v
  obtain ⟨X,hX,eX⟩ := u
  obtain ⟨Y,hY,eY⟩ := v
  have px : X^p = 1 := sl3Embed_injective (by rw [map_pow,eX,← map_pow,hx,map_one,map_one])
  have py : Y^p = 1 := sl3Embed_injective (by rw [map_pow,eY,← map_pow,hy,map_one,map_one])
  have n : X*Y ≠ Y*X := by
    intro q
    apply neq
    rw [← eX,← eY,← map_mul,← map_mul,q]
  obtain ⟨five,big,w,hw,o,d⟩ := sl3PairGL2 H hp hX hY px py n
  have mw : sl3Embed w ∈ sl3Conjugate K P := t ▸ mem_map_of_mem sl3Embed hw
  obtain ⟨g,hg,eg⟩ := mw
  change f g = sl3Embed w at eg
  have large (nx : (x.val - 1).det ≠ 0) : sl3LargeBlock K := by
    have dx : X.val.det ≠ 1 := by
      intro eq
      apply nx
      rw [← sl3DetShift P x]
      change ((f x).val - 1).det = 0
      rw [← eX]
      change (sl3Block X.val - 1).det = 0
      simp [sl3Block,det_fin_three,eq]
    have k := big dx
    rw [five] at k
    exact sl3PullLargeBlock r t k
  refine ⟨five,large,g,hg,?_,?_⟩
  · rw [← orderOf_injective f.toMonoidHom f.injective g]
    change orderOf (f g) = 6
    rw [eg,orderOf_injective sl3Embed sl3Embed_injective,o]
  · intro h
    apply sl3BlockSquare o d
    rw [← eg,← map_pow]
    change P*g^2*P⁻¹ ∈ sl3Center
    rwa [mem_center_iff.mp h P,mul_inv_cancel_right]

-- 全共役元が互いに可換なら、その生成群は可換正規部分群になる。
theorem sl3MovingPair {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G)
    {x : SL3C} (hx : x ∈ G) (ns : x ∉ sl3Center) :
    ∃ a ∈ G, ∃ b ∈ G, (a*x*a⁻¹)*(b*x*b⁻¹) ≠ (b*x*b⁻¹)*(a*x*a⁻¹) := by
  by_contra! h
  let s := {y : SL3C | ∃ a ∈ G, a*x*a⁻¹ = y}
  let K := Subgroup.closure s
  have le : K ≤ G := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,ha,rfl⟩
    exact G.mul_mem (G.mul_mem ha hx) (G.inv_mem ha)
  have n : G ≤ normalizer (K : Set SL3C) := by
    apply le_trans _ (normalizer_le_normalizer_closure s)
    intro g hg
    change ∀ y, y ∈ s ↔ g*y*g⁻¹ ∈ s
    intro y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨g*a,G.mul_mem hg ha,by group⟩
    · rintro ⟨a,ha,e⟩
      exact ⟨g⁻¹*a,G.mul_mem (G.inv_mem hg) ha,by
        rw [show g⁻¹*a*x*(g⁻¹*a)⁻¹ = g⁻¹*(a*x*a⁻¹)*g by group,e]; group⟩
  have ab : ⁅K,K⁆ = ⊥ := by
    rw [commutator_eq_bot_iff_le_centralizer]
    unfold K
    rw [centralizer_closure,Subgroup.closure_le]
    rintro _ ⟨a,ha,rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact h b hb a ha
  exact ns (sl3AbelianScalar hp le n ab (subset_closure (show x ∈ s from ⟨1,G.one_mem,by simp⟩)))

theorem sl3RepeatedPair {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G)
    {p : ℕ} (h : p = 5 ∨ p = 7) (m : sl3TwoMultipliers G p) :
    p = 5 ∧ sl3LargeBlock G ∧ sl3MixedSix G := by
  obtain ⟨x,hx,o,P,a,b,d⟩ := m
  have ns : x ∉ sl3Center := by
    intro e
    have := sl3FiniteCard sl3Center_card (by decide)
    have t := sl3Center.orderOf_dvd_natCard e
    rw [sl3Center_card,o] at t
    exact (show ¬ p ∣ 3 by rcases h with rfl|rfl <;> decide) t
  obtain ⟨u,hu,v,hv,n⟩ := sl3MovingPair hp hx ns
  let X (g : SL3C) := g*x*g⁻¹
  have mem (g : SL3C) (hg : g ∈ G) : X g ∈ G := G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg)
  have diag (g : SL3C) : (P*g⁻¹*X g*(P*g⁻¹)⁻¹).val = diagonal ![a,a,b] := by
    rw [show P*g⁻¹*X g*(P*g⁻¹)⁻¹ = P*x*P⁻¹ by unfold X; group,d]
  have pow (g : SL3C) : X g ^ p = 1 := by
    change MulAut.conj g x ^ p = 1
    rw [← map_pow,orderOf_dvd_iff_pow_eq_one.mp o.dvd,map_one]
  let K := Subgroup.closure ({X u,X v} : Set SL3C)
  have le : K ≤ G := (Subgroup.closure_le _).mpr
    (Set.insert_subset_iff.mpr ⟨mem u hu,Set.singleton_subset_iff.mpr (mem v hv)⟩)
  have : Finite K := Finite.of_injective _ (Subgroup.inclusion_injective le)
  have r : sl3Reducible K := sl3PairLine (diag u) (diag v)
  obtain ⟨e,large,w,hw,c,s⟩ := sl3ReduciblePair r h
    (show X u ∈ K from subset_closure (by simp)) (show X v ∈ K from subset_closure (by simp))
    (pow u) (pow v) n
  have nx : ((X u).val - 1).det ≠ 0 := by
    unfold X
    rw [sl3DetShift]
    exact sl3FiveNoFixed (o.trans e) d
  obtain ⟨L,lk,rest⟩ := large nx
  exact ⟨e,⟨L,lk.trans le,rest⟩,w,le hw,c,s⟩

/-- 定理38の p = 7 の場合。単純性も定理39も不要。 -/
theorem sl3Theorem38Seven {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G) :
    ¬ sl3TwoMultipliers G 7 := fun m =>
  (by decide : (7 : ℕ) ≠ 5) (sl3RepeatedPair hp (.inr rfl) m).1

/-- 定理38の p = 5 の場合に必要なのは定理39の位数6の場合だけである。 -/
theorem sl3Theorem38 {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G)
    (no : ¬ sl3MixedSix G) (p : ℕ) (m : p ∈ ({5,7} : Set ℕ)) :
    ¬ sl3TwoMultipliers G p := fun t => no (sl3RepeatedPair hp (by simpa using m) t).2.2

end
