import SL3.Section3_4.ThreeWeight

/-! 位数3の非スカラー元の中心化群とその共役から得られる重みの下界。 -/
open Subgroup Matrix
open scoped Classical
noncomputable section
variable {G : Subgroup SL3C}

-- 共役変換は重みを保つ。
theorem sl3WeightConj (g x : G) : sl3TraceWeight (MulAut.conj g x) = sl3TraceWeight x := by
  have tr (y : G) : (MulAut.conj g y).val.val.trace = y.val.val.trace := by
    change (g.val*y.val*g.val⁻¹).val.trace = _
    rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,trace_mul_cycle,
      ← SpecialLinearGroup.coe_mul,inv_mul_cancel,SpecialLinearGroup.coe_one,one_mul]
  unfold sl3TraceWeight
  rw [← map_inv,tr,tr]

-- 中心化群の左剰余類は、共役による元の移り先から決まる。
theorem sl3ConjCoset (x : G) (C : Subgroup G) (e : C = centralizer ({x} : Set G)) :
    Function.Injective (fun u : G ⧸ C => MulAut.conj u.out x) := by
  subst C
  intro u v h
  change u.out*x*u.out⁻¹ = v.out*x*v.out⁻¹ at h
  rw [← QuotientGroup.out_eq' u,← QuotientGroup.out_eq' v,QuotientGroup.eq,
    mem_centralizer_singleton_iff]
  change u.out⁻¹*v.out*x = x*(u.out⁻¹*v.out)
  calc
    _ = u.out⁻¹*(v.out*x*v.out⁻¹)*v.out := by group
    _ = _ := by rw [← h]; group

-- ある冪が非スカラーの位数3の元になるとき、その元と可換な非単位の三乗根は高々8個。
theorem sl3ThreeMultiplicity [Finite G] {X : Type} [Fintype X] (f : X → G)
    (inj : Function.Injective f) (ne : ∀ i, f i ≠ 1) (pow : ∀ i, f i ^ 3 = 1)
    {y : G} (ns : y.val ∉ sl3Center) (p : y^3 = 1) (cm : ∀ i, Commute (f i) y) :
    Fintype.card X ≤ 8 := by
  let C := centralizer ({y} : Set G)
  have : IsMulCommutative C := sl3CoreComm ns p
  let K := (sl3CubeHom C).ker
  let := Fintype.ofFinite K
  let t : X → K := fun i => ⟨⟨f i,mem_centralizer_singleton_iff.mpr (cm i)⟩,pow i⟩
  have a : Function.Injective t := fun i j h => inj (congrArg (fun u : K => u.val.val) h)
  have b : (1 : K) ∉ Set.range t := by
    rintro ⟨i,h⟩
    exact ne i (congrArg (fun u : K => u.val.val) h)
  have l := Fintype.card_lt_of_injective_of_notMem t a b
  rw [← Nat.card_eq_fintype_card (α:=K)] at l
  exact Nat.le_of_lt_succ (l.trans_le (sl3CubeKernel C))

-- 各点の逆像が高々8個であれば、重みを重複して数えた総和は全体の高々8倍になる。
theorem sl3SumEight {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y)
    (w : Y → ℝ) (pos : ∀ y, 0 ≤ w y) (bound : ∀ y, Fintype.card {x // f x = y} ≤ 8) :
    ∑ x, w (f x) ≤ 8 * ∑ y, w y := by
  rw [← Fintype.sum_fiberwise f (fun x => w (f x)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have e (x : {x // f x = y}) : w (f x.val) = w y := congrArg w x.property
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound y) (pos y)

-- 3部分の大きな中心化群に素数 p が現れないなら、p の倍数でない位数の元が
-- 重みの少なくとも四分の一を占める。
set_option maxHeartbeats 160000 in
theorem sl3ThreeDensity [Fintype G] (x : G) (ns : x.val ∉ sl3Center) (px : x^3 = 1)
    (tr : x.val.val.trace = 0) (C : Subgroup G) (e : C = centralizer ({x} : Set G))
    (d : 81 ∣ Nat.card C) {m : ℕ} (co : Nat.Coprime 3 m)
    (exp : ∀ y : G, (y^(3*m))^3 = 1) {p : ℕ} (no : ¬ p ∣ Nat.card C) :
    (Nat.card G : ℝ) ≤ 4 * ∑ y : {y : G // ¬ p ∣ orderOf y}, sl3TraceWeight y.val := by
  have : IsMulCommutative C := e.symm ▸ sl3CoreComm ns px
  let := Fintype.ofFinite C
  let power : C →* G := {
    toFun y := y.val^(3*m)
    map_one' := one_pow _
    map_mul' a b := (show Commute a.val b.val from congrArg Subtype.val (mul_comm' a b)).mul_pow _ }
  let B := (sl3Scalars G).comap power
  have i := sl3PowerIndex C d co B (fun _ h => h)
  have mx : x ∈ C := by rw [e]; exact mem_centralizer_singleton_iff.mpr (Commute.refl x)
  have bx : (⟨x,mx⟩ : C) ∈ B := by
    change x^(3*m) ∈ sl3Scalars G
    rw [pow_mul,px,one_pow]; exact one_mem _
  have lower := sl3TraceOutside C B i ⟨x,mx⟩ bx tr
  let S := {y : C // y ∉ B}
  let X := (G ⧸ C) × S
  let Y := {y : G // ¬ p ∣ orderOf y}
  let := Fintype.ofFinite (G ⧸ C)
  let a (u : X) := MulAut.conj u.1.out
  have nd (g : MulAut G) (y : C) : ¬ p ∣ orderOf (g y.val) := by
    change ¬ p ∣ orderOf (g.toMonoidHom y.val)
    rw [orderOf_injective g.toMonoidHom g.injective y.val]
    exact fun h => no (h.trans (C.orderOf_dvd_natCard y.property))
  let f : X → Y := fun u => ⟨a u u.2.val.val,nd (a u) u.2.val⟩
  have b (y : Y) : Fintype.card {u : X // f u = y} ≤ 8 := by
    let T := {u : X // f u = y}
    by_cases empty : IsEmpty T
    · change Fintype.card T ≤ 8
      simp
    obtain ⟨u⟩ := not_isEmpty_iff.mp empty
    have eq (t : T) : a t.val t.val.2.val.val = y.val := congrArg Subtype.val t.property
    have reg : (y.val^(3*m)).val ∉ sl3Center := by
      intro h
      have z : y.val^(3*m) ∈ sl3Scalars G := h
      rw [← eq u,← map_pow] at z
      have r := Subgroup.Normal.conj_mem (H:=sl3Scalars G) _ z u.val.1.out⁻¹
      apply u.val.2.property
      change u.val.2.val.val^(3*m) ∈ sl3Scalars G
      simpa [a,MulAut.conj_apply,mul_assoc] using r
    let j : T → G := fun t => a t.val x
    have inj : Function.Injective j := by
      intro v w h
      have r : v.val.1 = w.val.1 := sl3ConjCoset x C e h
      have same : a v.val = a w.val := congrArg (fun q : G ⧸ C => MulAut.conj q.out) r
      apply Subtype.ext
      refine Prod.ext r (Subtype.ext (Subtype.ext ?_))
      apply (a v.val).injective
      rw [eq,same,eq]
    apply sl3ThreeMultiplicity j inj _ _ reg (exp _) _
    · intro t h
      exact ns (by rw [show x = 1 from (a t.val).injective (h.trans (map_one _).symm)]
                   exact sl3Center.one_mem)
    · intro t
      unfold j
      rw [← map_pow,px,map_one]
    intro t
    have mt := e.le t.val.2.val.property
    rw [mem_centralizer_singleton_iff] at mt
    rw [← eq t]
    exact (mt.symm.map (a t.val)).pow_right _
  have upper := sl3SumEight f (fun y => sl3TraceWeight y.val) (fun y => (sl3TraceRange y.val).1) b
  have w (u : X) : sl3TraceWeight (f u).val = sl3TraceWeight u.2.val.val :=
    sl3WeightConj _ _
  simp only [w,X,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,← index_eq_card] at upper
  have h := mul_le_mul_of_nonneg_left lower (show (0 : ℝ) ≤ C.index by positivity)
  rw [mul_left_comm,← Nat.cast_mul,C.index_mul_card] at h
  linarith only [upper,h]
end
