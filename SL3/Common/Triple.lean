import SL3.Common.Pair

/-! §§3.4.1–2. 行列と置換で同じ関係式を検証し、直積で生成した部分群の
両射影が全単射になることから同型を作る。 -/
open Subgroup
noncomputable section
variable {Γ Δ : Type} [Group Γ] [Group Δ]

-- 三つの元 x、y、z が生成する部分群を定める。
def sl3Triple (x y z : Γ) := Subgroup.closure ({x,y,z} : Set Γ)

-- 生成元の関係式と剰余類の遷移から三元生成群の位数 q p (p+1) を求める。
theorem sl3TripleCard {x y z : Γ} {p q a b c : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hx : x^p = 1) (hy : y^q = 1) (hz : z^2 = 1)
    (flip : y*x = x^a*y) (rev : x*y = y*x^b) (comm : z*y = y^c*z)
    (nc : y*x ≠ x*y) (out : z ∉ sl3Pair x y)
    (sw : ∀ i < p, 0 < i → ∃ k ∈ sl3Pair x y, ∃ j < p, z*x^i*z = k*(z*x^j)) :
    Nat.card (sl3Triple x y z) = q*p*(p+1) := by
  have ne : x ≠ 1 := by intro e; rw [e,mul_one,one_mul] at nc; contradiction
  have h := sl3PairStep hx ne hy flip nc
  have card : Nat.card (sl3Pair x y) = q*p := by rw [h.1,Nat.card_zpowers,orderOf_eq_prime hx ne]
  have := sl3FiniteCard card (Nat.mul_pos (Fact.out : q.Prime).pos (Fact.out : p.Prime).pos)
  have xm : x ∈ sl3Pair x y := subset_closure (by simp)
  have ym : y ∈ sl3Pair x y := subset_closure (by simp)
  have gen : sl3Triple x y z = Subgroup.closure (insert z ({x,y} : Set Γ)) := by
    unfold sl3Triple; congr 1; ext; simp; tauto
  have le : sl3Pair x y ≤ sl3Triple x y z := by
    apply Subgroup.closure_mono; intro g hg; simp at hg ⊢; tauto
  have step : ∀ g ∈ ({x,y} : Set Γ), sl3Move (sl3Pair x y) x z g p := by
    simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
    exact ⟨sl3MoveCycle hx,sl3MoveFlip hx ym rev comm⟩
  have eq := sl3Cosets (K := sl3Pair x y) (G := sl3Triple x y z) (Fact.out : p.Prime).pos gen subset_closure le xm out hz step sw
  rw [eq.1,card]

-- 第三の元 z が x と y の生成部分群に属さないための条件を示す。
theorem sl3OutsidePair {x y z : Γ} {p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hx : x^p = 1) (hy : y^q = 1) (flip : y*x = x^a*y) (nc : y*x ≠ x*y)
    (out : ∀ i : Fin p, ∀ j : Fin q, x^i.val*y^j.val ≠ z) : z ∉ sl3Pair x y := by
  intro h
  have ne : x ≠ 1 := by intro e; rw [e,mul_one,one_mul] at nc; contradiction
  obtain ⟨j,hj,k,hk,e⟩ := (sl3PairStep hx ne hy flip nc).2.2 _ h
  obtain ⟨i,hi,rfl⟩ := sl3PowerRange hx ne hk
  exact out ⟨i,hi⟩ ⟨j,hj⟩ e.symm

-- 射影を使って直積群の元が指定した二元生成部分群に属さないことを示す。
theorem sl3OutsideProd {x y z : Γ} (u v w : Δ) (h : z ∉ sl3Pair x y) :
    (z,w) ∉ sl3Pair (x,u) (y,v) := by
  have le : sl3Pair (x,u) (y,v) ≤ (sl3Pair x y).comap (MonoidHom.fst _ _) := by
    apply (Subgroup.closure_le _).mpr
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨show x ∈ sl3Pair x y from subset_closure (by simp),
      show y ∈ sl3Pair x y from subset_closure (by simp)⟩
  exact fun e => h (le e)

-- 有限部分群とその準同型像の位数が等しいとき、制限写像から同型を作る。
def sl3MapEquiv (K : Subgroup Γ) [Finite K] (f : Γ →* Δ) (H : Subgroup Δ)
    (eq : K.map f = H) (card : Nat.card K = Nat.card H) : K ≃* H :=
  (MulEquiv.ofBijective (f.subgroupMap K)
    ((Nat.bijective_iff_surjective_and_card _).mpr
      ⟨f.subgroupMap_surjective K,by rw [eq,card]⟩)).trans (MulEquiv.subgroupCongr eq)

-- 二つの三元生成群と対応する直積内の生成群の位数がすべて一致すれば両群の同型を得る。
def sl3TripleEquiv (x y z : Γ) (u v w : Δ) {n : ℕ} (pos : 0 < n)
    (a : Nat.card (sl3Triple x y z) = n) (b : Nat.card (sl3Triple u v w) = n)
    (c : Nat.card (sl3Triple (x,u) (y,v) (z,w)) = n) :
    sl3Triple x y z ≃* sl3Triple u v w := by
  have := sl3FiniteCard c pos
  let K := sl3Triple (x,u) (y,v) (z,w)
  exact (sl3MapEquiv K (MonoidHom.fst _ _) _ (by simp [K,sl3Triple,MonoidHom.map_closure])
    (c.trans a.symm)).symm.trans
    (sl3MapEquiv K (MonoidHom.snd _ _) _ (by simp [K,sl3Triple,MonoidHom.map_closure])
    (c.trans b.symm))

end
