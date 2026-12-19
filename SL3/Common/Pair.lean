import SL3.Common.Cosets

open Subgroup
noncomputable section
variable {Γ : Type} [Group Γ]

-- 二つの元 x と y が生成する部分群を定める。
def sl3Pair (x y : Γ) := Subgroup.closure ({x,y} : Set Γ)

-- 素数位数の生成元の交換関係と非可換性から、x の巡回部分群を y で拡大する際の三条件を導く。
theorem sl3PairStep {x y : Γ} {p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hx : x^p = 1) (hne : x ≠ 1) (hy : y^q = 1)
    (flip : y*x = x^a*y) (nc : y*x ≠ x*y) :
    sl3Step (zpowers x) (sl3Pair x y) y q := by
  have hc : Nat.card (zpowers x) = p := (Nat.card_zpowers _).trans (orderOf_eq_prime hx hne)
  have : Finite (Subgroup.closure ({x} : Set Γ)) := by
    rw [← zpowers_eq_closure]; exact sl3FiniteCard hc (Fact.out : p.Prime).pos
  apply sl3Extension
  · rw [zpowers_eq_closure,zpowers_eq_closure,← Subgroup.closure_union]; rfl
  · rw [zpowers_eq_closure]
    apply sl3NormalizesClosure
    simp only [Set.forall_mem_singleton,flip,mul_inv_cancel_right,← zpowers_eq_closure]
    exact pow_mem (mem_zpowers x) _
  · rw [hy]; exact one_mem _
  · rintro ⟨i,rfl⟩
    exact nc ((Commute.refl x).zpow_left i).eq

-- 代表 z xⁱ に右から x を掛けたときの指数の巡回を示す。
theorem sl3MoveCycle {K : Subgroup Γ} {x z : Γ} {p : ℕ}
    (hx : x^p = 1) : sl3Move K x z x p := by
  intro i hi
  by_cases e : i+1 = p
  · exact ⟨1,one_mem _,0,by omega,by rw [mul_assoc,← pow_succ,e,hx,pow_zero,one_mul]⟩
  exact ⟨1,one_mem _,i+1,by omega,by rw [one_mul,pow_succ,mul_assoc]⟩

-- 代表 z xⁱ に右から y を掛けたときの剰余類の移り方を求める。
theorem sl3MoveFlip {K : Subgroup Γ} {x y z : Γ} {p a b : ℕ}
    (hx : x^p = 1) (hy : y ∈ K) (flip : x*y = y*x^a) (comm : z*y = y^b*z) :
    sl3Move K x z y p := by
  intro i hi
  have eq : x^i*y = y*x^(a*i) := by
    clear hi
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',mul_assoc,ih,← mul_assoc,flip,mul_assoc,← pow_add,
        Nat.mul_succ,add_comm a]
  refine ⟨_,K.pow_mem hy b,(a*i)%p,Nat.mod_lt _ (by omega),?_⟩
  have red : x^(a*i) = x^(a*i%p) := by
    conv_lhs => rw [← Nat.mod_add_div (a*i) p,pow_add,pow_mul,hx,one_pow,mul_one]
  rw [mul_assoc,eq,← mul_assoc,comm,red,mul_assoc]

-- 巡回部分群の各元を指数が p 未満の自然数冪で表す。
theorem sl3PowerRange {x g : Γ} {p : ℕ} [Fact p.Prime] (h : x^p = 1)
    (ne : x ≠ 1) (hg : g ∈ zpowers x) : ∃ i < p, x^i = g := by
  classical
  have hf : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,(Fact.out : p.Prime).pos,h⟩
  simpa [orderOf_eq_prime h ne,Finset.mem_image] using hf.mem_zpowers_iff_mem_range_orderOf.mp hg

end
