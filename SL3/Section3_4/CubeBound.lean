import SL3.Section3_4.NinthRoots

/-! §3.5 p.50. 3乗が非自明なスカラーとなる元を取り出すための可換群の位数評価。 -/
open Subgroup Matrix
noncomputable section

-- 同時対角化後に最初の2成分を記録する。行列式が1なので残りも決まる。
theorem sl3DiagonalRank {n : ℕ} [NeZero n] {K : Subgroup SL3C} [Finite K] (ab : IsMulCommutative K)
    (exp : ∀ g ∈ K, g^n = 1) : Nat.card K ≤ n*n := by
  have c (x : SL3C) (hx : x ∈ K) (y : SL3C) (hy : y ∈ K) : x*y = y*x :=
    congrArg Subtype.val (mul_comm' (⟨x,hx⟩ : K) ⟨y,hy⟩)
  obtain ⟨P,h⟩ := sl3SimultaneousDiagonal c
  let f := (MulAut.conj P).toMonoidHom.comp K.subtype
  choose a ha using fun g : K => h _ g.property
  have d (g : K) : (f g).val = diagonal (a g) := ha g
  have power (g : K) (i : Fin 3) : a g i ^ n = 1 := by
    have e := congrArg Subtype.val
      (show f g ^ n = 1 by rw [← map_pow,show g^n = 1 from Subtype.ext (exp _ g.property),map_one])
    rw [SpecialLinearGroup.coe_pow,d,diagonal_pow,SpecialLinearGroup.coe_one] at e
    simpa using congrFun (congrFun e i) i
  have det (g : K) : a g 0 * a g 1 * a g 2 = 1 := by
    have e := (f g).property
    rw [d,det_diagonal] at e
    simpa [Fin.prod_univ_succ,mul_assoc] using e
  have r : IsPrimitiveRoot (sl3Root n) n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  choose t ht he using fun x l => r.eq_pow_of_pow_eq_one (power x l)
  let tag (x : K) : Fin n × Fin n := (⟨t x 0,ht x 0⟩,⟨t x 1,ht x 1⟩)
  have inj : Function.Injective tag := by
    intro x y e
    have u : a x 0 = a y 0 := by
      rw [← he,← he,show t x 0 = t y 0 from congrArg (fun z => z.1.val) e]
    have v : a x 1 = a y 1 := by
      rw [← he,← he,show t x 1 = t y 1 from congrArg (fun z => z.2.val) e]
    have w : a x 2 = a y 2 := by
      apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (det x))
      rw [det x,u,v,det y]
    have m : a x = a y := by funext i; fin_cases i <;> assumption
    apply K.subtype_injective
    apply (MulAut.conj P).injective
    exact (show f x = f y from Subtype.ext (by rw [d,d,m]))
  simpa [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective tag inj

theorem sl3ThreeRank {K : Subgroup SL3C} [Finite K] (ab : IsMulCommutative K)
    (exp : ∀ g ∈ K, g^3 = 1) : Nat.card K ≤ 9 := sl3DiagonalRank ab exp

-- 非スカラーで3乗が1なら、三つの固有値は相異なる。
theorem sl3ThreeCentralizer {x : SL3C} (p : x^3 = 1) (ns : x ∉ sl3Center)
    {g h : SL3C} (u : Commute g x) (v : Commute h x) : Commute g h := by
  have o : orderOf x = 3 := orderOf_eq_prime p (fun e => ns (e.symm ▸ sl3Center.one_mem))
  have := sl3FiniteCard ((Nat.card_zpowers x).trans o) (by decide)
  have c : ∀ a ∈ zpowers x, ∀ b ∈ zpowers x, a*b = b*a := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ((Commute.refl x).zpow_left i |>.zpow_right j).eq
  obtain ⟨P,m⟩ := sl3SimultaneousDiagonal c
  obtain ⟨a,e⟩ := m x (mem_zpowers x)
  let f := MulAut.conj P
  change (f x).val = diagonal a at e
  have det := (f x).property
  rw [e,det_diagonal] at det
  have d : a 0 * a 1 * a 2 = 1 := by simpa [Fin.prod_univ_succ,mul_assoc] using det
  have pow (i : Fin 3) : a i ^ 3 = 1 := by
    have z := congrArg Subtype.val (show f x ^ 3 = 1 by rw [← map_pow,p,map_one])
    rw [SpecialLinearGroup.coe_pow,e,diagonal_pow,SpecialLinearGroup.coe_one] at z
    simpa using congrFun (congrFun z i) i
  have neq (b : ∀ i, a i = a 0) : False := by
    have z := sl3ScalarDiag e b
    apply ns
    have t : P⁻¹*(P*x*P⁻¹)*P ∈ sl3Center := by
      change P⁻¹*f x*P ∈ sl3Center
      rw [mem_center_iff.mp z P⁻¹,mul_assoc,inv_mul_cancel,mul_one]; exact z
    simpa [mul_assoc] using t
  have cancel (i j : Fin 3) (s : a i * a i * a j = 1) : a j = a i :=
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one s) (by rw [s,← sq,← pow_succ,pow])
  have n01 : a 0 ≠ a 1 := by
    intro t
    rw [← t] at d
    exact neq (by intro i; fin_cases i <;> first | rfl | exact t.symm | exact cancel 0 2 d)
  have n02 : a 0 ≠ a 2 := by
    intro t
    exact n01 (cancel 0 1 (by rw [← t] at d; linear_combination d)).symm
  have n12 : a 1 ≠ a 2 := by
    intro t
    exact n01 (cancel 1 0 (by rw [← t] at d; linear_combination d))
  have inj : Function.Injective a := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all only [Fin.zero_eta,ne_eq] <;> grind
  obtain ⟨b,hb⟩ := sl3DiagonalCentralizer e inj (u.map f).eq
  obtain ⟨l,hl⟩ := sl3DiagonalCentralizer e inj (v.map f).eq
  apply f.injective
  rw [map_mul,map_mul]
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,hb,hl,diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  congr 1; funext i; exact mul_comm _ _

variable {G : Subgroup SL3C}

def sl3CubeHom (C : Subgroup G) [IsMulCommutative C] : C →* G where
  toFun x := x.val ^ 3
  map_one' := one_pow _
  map_mul' x y := (show Commute x.val y.val from congrArg Subtype.val (mul_comm' x y)).mul_pow _

theorem sl3CubeNormal (C : Subgroup G) [IsMulCommutative C] [C.Normal] :
    (sl3CubeHom C).range.Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ g
  refine ⟨⟨g*x.val*g⁻¹,Subgroup.Normal.conj_mem _ x.property g⟩,?_⟩
  exact (map_pow (MulAut.conj g) x.val 3).symm

theorem sl3CubeKernel [Finite G] (C : Subgroup G) [IsMulCommutative C] :
    Nat.card (sl3CubeHom C).ker ≤ 9 := by
  let f := G.subtype.comp C.subtype
  let K := (sl3CubeHom C).ker.map f
  have inj : Function.Injective f := G.subtype_injective.comp C.subtype_injective
  have eq : Nat.card K = Nat.card (sl3CubeHom C).ker := card_map_of_injective inj
  have := sl3FiniteCard eq Nat.card_pos
  rw [← eq]
  apply sl3ThreeRank
  · apply IsMulCommutative.of_comm
    rintro ⟨_,⟨x,hx,rfl⟩⟩ ⟨_,⟨y,hy,rfl⟩⟩
    exact Subtype.ext (by change f x * f y = f y * f x; rw [← map_mul,← map_mul,mul_comm'])
  · rintro _ ⟨x,hx,rfl⟩
    exact congrArg G.subtype (show x.val ^ 3 = 1 from hx)

def sl3ScalarCube (G : Subgroup SL3C) : Prop :=
  ∃ x ∈ G, x^3 ∈ sl3Center ∧ x^3 ≠ 1

theorem sl3CubeImage [Finite G] (C : Subgroup G) [IsMulCommutative C]
    (exp : ∀ x : G, x^9 = 1) (no : ¬ sl3ScalarCube G) :
    ¬ 9 ∣ Nat.card (sl3CubeHom C).range := by
  intro d
  obtain ⟨B,hb,le⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_three
    (sl3CubeHom C).range (show 3^2 ∣ Nat.card (sl3CubeHom C).range from d)
  let K := B.map G.subtype
  have ck : Nat.card K = 9 := (card_map_of_injective G.subtype_injective).trans hb
  have e (x : SL3C) (hx : x ∈ K) : x^3 = 1 := by
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨z,rfl⟩ := le hy
    exact congrArg G.subtype (show (z.val^3)^3 = 1 by rw [← pow_mul]; exact exp _)
  obtain ⟨_,⟨y,hy,rfl⟩,ne,sc⟩ := sl3NineScalar ck e
  obtain ⟨z,rfl⟩ := le hy
  exact no ⟨z.val.val,z.val.property,sc,ne⟩

theorem sl3CubeSize [Finite G] (C : Subgroup G) [IsMulCommutative C] :
    Nat.card C ≤ Nat.card (sl3CubeHom C).range * 9 := by
  have c := card_eq_card_quotient_mul_card_subgroup (sl3CubeHom C).ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (sl3CubeHom C)).toEquiv] at c
  exact c.le.trans (Nat.mul_le_mul_left _ (sl3CubeKernel C))

end
