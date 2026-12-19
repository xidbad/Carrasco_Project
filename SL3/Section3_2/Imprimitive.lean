import Mathlib.Analysis.Complex.Polynomial.Basic
import SL3.Section3_1.Intransitive

/-! §3.2 pp.36–38. 定理27は置換像を用いる。対角部分は作用の核に残る。 -/
open Matrix
noncomputable section

-- 3次元空間を同じ次元の複数の非零ブロックに分けると3本の直線になる。
theorem sl3BlockSizes {k m : ℕ} (hk : 1 < k) (h : 3 = k * m) :
    k = 3 ∧ m = 1 := by
  have d : k ∣ 3 := ⟨m,h⟩
  have e := ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd k d).resolve_left (by omega)
  subst k
  omega

-- 座標を巡回させる行列 T を定める。
def sl3T : SL3C := ⟨!![0,1,0;0,0,1;1,0,0], by simp [det_fin_three]⟩
-- 第2・第3座標を係数付きで交換する行列式 1 の行列 Q を定める。
def sl3Q (a b c : ℂ) (h : a*b*c = -1) : SL3C :=
  ⟨!![a,0,0;0,0,b;0,c,0], by simp [det_fin_three]; linear_combination -h⟩

-- 対角部分群と巡回置換行列 T で生成される群を C 型とする。
def sl3TypeC (G : Subgroup SL3C) :=
  ∃ A : Subgroup SL3C, sl3TypeA A ∧ G = Subgroup.closure (insert sl3T (A : Set SL3C))

-- 対角部分群に T と係数付き交換行列 Q を加えて生成される群を D 型とする。
def sl3TypeD (G : Subgroup SL3C) :=
  ∃ A : Subgroup SL3C, sl3TypeA A ∧ ∃ (a b c : ℂ) (h : a*b*c = -1),
    G = Subgroup.closure (insert (sl3Q a b c h) (insert sl3T (A : Set SL3C)))

/-- p.38. P = ∛(bc²) diag(1, 1/(bc), 1/c) を用いる。 -/
theorem sl3NormalizeCycle (g : SL3C) (a b c : ℂ)
    (e : g.val = !![0,a,0;0,0,b;c,0,0]) :
    ∃ P : SL3C, P * g * P⁻¹ = sl3T ∧ ∃ x y z : ℂ, P.val = !![x,0,0;0,y,0;0,0,z] := by
  have hd := g.property
  rw [e] at hd
  simp [det_fin_three] at hd
  have hb : b ≠ 0 := by intro u; simp [u] at hd
  have hc : c ≠ 0 := by intro u; simp [u] at hd
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (b*c^2) (by decide : 0 < 3)
  have h0 : r ≠ 0 := by intro u; simp [u,hb,hc] at hr
  let P : SL3C := ⟨!![r,0,0;0,r/(b*c),0;0,0,r/c], by
    simp [det_fin_three]
    field_simp
    linear_combination hr⟩
  refine ⟨P,?_,_,_,_,rfl⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change P.val * g.val = sl3T.val * P.val
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P,sl3T,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    field_simp
  linear_combination hd

-- 3本の直線に作用する置換群を表す。
abbrev Perm3C := Equiv.Perm (Fin 3)
-- 三つの添字を巡回させる置換 τ を定める。
def sl3Tau : Perm3C := Equiv.swap 0 2 * Equiv.swap 1 2
-- 後ろの二つの添字を入れ替える互換 σ を定める。
def sl3Sigma : Perm3C := Equiv.swap 1 2

-- 3点の置換を τ と σ の積で表される6通りに分ける。
theorem sl3SixPermutations (s : Perm3C) :
    s = 1 ∨ s = sl3Tau ∨ s = sl3Tau * sl3Tau ∨ s = sl3Sigma ∨
      s = sl3Tau * sl3Sigma ∨ s = sl3Tau * sl3Tau * sl3Sigma := by
  have h : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (i,j,k) = (0,1,2) ∨ (i,j,k) = (2,0,1) ∨ (i,j,k) = (1,2,0) ∨
      (i,j,k) = (0,2,1) ∨ (i,j,k) = (2,1,0) ∨ (i,j,k) = (1,0,2) := by decide
  rcases h (s 0) (s 1) (s 2) (s.injective.ne (by decide)) (s.injective.ne (by decide))
    (s.injective.ne (by decide)) with e|e|e|e|e|e
  all_goals simp only [Prod.mk.injEq] at e
  · left
    ext i; fin_cases i <;> simp [e]
  · right; left
    ext i; fin_cases i <;> simp [e,sl3Tau,Equiv.swap_apply_def]
  · right; right; left
    ext i; fin_cases i <;> simp [e,sl3Tau,Equiv.swap_apply_def]
  · right; right; right; left
    ext i; fin_cases i <;> simp [e,sl3Sigma,Equiv.swap_apply_def]
  · right; right; right; right; left
    ext i; fin_cases i <;> simp [e,sl3Tau,sl3Sigma,Equiv.swap_apply_def]
  · right; right; right; right; right
    ext i; fin_cases i <;> simp [e,sl3Tau,sl3Sigma,Equiv.swap_apply_def]

/-- 定理27の生成の議論。置換像の代表元と核から全体を復元する。 -/
theorem sl3LiftGenerators {G : Subgroup SL3C} (ρ : G →* Perm3C)
    (t : G) (ht : ρ t = sl3Tau) (X : Set SL3C) (hx : X ⊆ G)
    (hk : (ρ.ker.map G.subtype : Set SL3C) ⊆ X) (tx : t.val ∈ X)
    (hq : ∀ q : G, ρ q = sl3Sigma → q.val ∈ Subgroup.closure X) :
    G = Subgroup.closure X := by
  let H := Subgroup.closure X
  have tm : t.val ∈ H := Subgroup.subset_closure tx
  have ker : ∀ g : G, ρ g = 1 → g.val ∈ H :=
    fun g hg => Subgroup.subset_closure (hk ⟨g,hg,rfl⟩)
  have step (g : G) (h : (t⁻¹ * g).val ∈ H) : g.val ∈ H := by
    simpa using H.mul_mem tm h
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr hx)
  intro x hx'
  let g : G := ⟨x,hx'⟩
  change g.val ∈ H
  rcases sl3SixPermutations (ρ g) with e|e|e|e|e|e
  · exact ker g e
  · exact step g (ker _ (by simp [ht,e]))
  · exact step g (step _ (ker _ (by simp [ht,e])))
  · exact hq g e
  · exact step g (hq _ (by simp [ht,e]))
  · exact step g (step _ (hq _ (by simp [ht,e,mul_assoc])))

/-- §3.2.1–2. T を選んだ座標で、(23) の持ち上げの有無が C と D を分ける。 -/
theorem sl3Section32 (G : Subgroup SL3C) (ρ : G →* Perm3C)
    (support : ∀ g : G, ∀ i j, i ≠ ρ g j → g.val.val i j = 0)
    (ht : sl3T ∈ G) (htau : ρ ⟨sl3T,ht⟩ = sl3Tau) :
    sl3TypeC G ∨ sl3TypeD G := by
  let A := ρ.ker.map G.subtype
  have ha : sl3TypeA A := by
    rintro _ ⟨g,hg,rfl⟩
    have e : ρ g = 1 := hg
    have z := support g
    rw [e] at z
    refine ⟨g.val.val 0 0,g.val.val 1 1,g.val.val 2 2,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact z _ _ (by decide)
  have sub : (A : Set SL3C) ⊆ G := by rintro _ ⟨g,_,rfl⟩; exact g.property
  have hh := Set.insert_subset ht sub
  by_cases h : ∃ q : G, ρ q = sl3Sigma
  · obtain ⟨q,eq⟩ := h
    have z := support q
    rw [eq] at z
    let a := q.val.val 0 0
    let b := q.val.val 1 2
    let c := q.val.val 2 1
    have mat : q.val.val = !![a,0,0;0,0,b;0,c,0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact z _ _ (by decide)
    have d := q.val.property
    rw [mat] at d
    simp [det_fin_three] at d
    have abc : a*b*c = -1 := by linear_combination -d
    refine .inr ⟨A,ha,a,b,c,abc,?_⟩
    rw [show sl3Q a b c abc = q.val from Subtype.ext mat.symm]
    apply sl3LiftGenerators ρ _ htau _ (Set.insert_subset q.property hh)
      (fun _ hx => .inr (.inr hx)) (.inr (.inl rfl))
    intro u hu
    have k : q⁻¹ * u ∈ ρ.ker := by rw [MonoidHom.mem_ker]; simp [eq,hu]
    have l : (q⁻¹ * u).val ∈ A := ⟨_,k,rfl⟩
    let H := Subgroup.closure (insert q.val (insert sl3T (A : Set SL3C)))
    have m : q.val ∈ H := Subgroup.subset_closure (.inl rfl)
    have n : (q⁻¹ * u).val ∈ H := Subgroup.subset_closure (.inr (.inr l))
    simpa using H.mul_mem m n
  · exact .inl ⟨A,ha,sl3LiftGenerators ρ _ htau _ hh (fun _ hx => .inr hx)
      (.inl rfl) (fun q e => (h ⟨q,e⟩).elim)⟩

end
