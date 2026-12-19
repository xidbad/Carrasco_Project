import SL3.Section3_4.FourthRoots
import SL3.Section3_4.NineIndex
import SL3.Section3_4.TwoCounts

/-! 3部分群と7部分群の作用を比較し、位数49の元に対する仮定を除く。 -/
open Subgroup Matrix
noncomputable section
local instance sl3SevenPrimeFact : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance sl3SevenFiveFact : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {G : Subgroup SL3C} [Finite G]

-- 位数 p の元に重複固有値がなければ、その中心化群は同時対角化できる。
omit [Finite G] in
theorem sl3RegularOfDistinct {p : ℕ} (pos : 0 < p)
    (no : ¬ sl3TwoMultipliers G p) : sl3RegularPrime G p := by
  intro x g h o u v
  have ox := (orderOf_injective G.subtype G.subtype_injective x).trans o
  have := sl3FiniteCard ((Nat.card_zpowers x.val).trans ox) pos
  have ab : ∀ a ∈ zpowers x.val, ∀ b ∈ zpowers x.val, a*b = b*a := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ((Commute.refl x.val).zpow_left i |>.zpow_right j).eq
  obtain ⟨P,m⟩ := sl3SimultaneousDiagonal ab
  obtain ⟨a,e⟩ := m x.val (mem_zpowers _)
  have d : (P*x.val*P⁻¹).val = diagonal ![a 0,a 1,a 2] := by
    rw [e]; congr 1; funext i; fin_cases i <;> rfl
  have distinct {A : SL3C} {b c w : ℂ}
      (s : (A*x.val*A⁻¹).val = diagonal ![b,c,w]) : b ≠ c := by
    intro t
    subst c
    exact no ⟨_,x.property,ox,A,b,w,s⟩
  have n01 := distinct d
  have n12 := distinct (sl3RotateDiagonal d)
  have n20 := distinct (sl3RotateDiagonal (sl3RotateDiagonal d))
  have inj : Function.Injective a := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all only [Fin.zero_eta,ne_eq] <;> grind
  let f := (MulAut.conj P).toMonoidHom.comp G.subtype
  change (f x).val = diagonal a at e
  obtain ⟨b,hb⟩ := sl3DiagonalCentralizer e inj (u.map f).eq
  obtain ⟨l,hl⟩ := sl3DiagonalCentralizer e inj (v.map f).eq
  apply (show Function.Injective f from (MulAut.conj P).injective.comp G.subtype_injective)
  rw [map_mul,map_mul]
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,hb,hl,diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  congr 1; funext i; exact mul_comm _ _

-- 3部分と7部分を取り除いた位数は 8・25 の約数である。
theorem sl3ThreeSevenBound (P : Sylow 3 G) (Q : Sylow 7 G)
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card G) (five : ¬ 125 ∣ Nat.card G) :
    Nat.card G ∣ 200 * (Nat.card P.toSubgroup * Nat.card Q.toSubgroup) := by
  let n := Nat.card G
  let m := 200 * (Nat.card P.toSubgroup * Nat.card Q.toSubgroup)
  have pos : n ≠ 0 := Nat.card_pos.ne'
  have pm : m ≠ 0 := by unfold m; have := Nat.card_pos (α:=P.toSubgroup); have := Nat.card_pos (α:=Q.toSubgroup); positivity
  have b (p k : ℕ) (pr : p.Prime) (no : ¬ p^(k+1) ∣ n) (yes : p^k ∣ 200) :
      n.factorization p ≤ m.factorization p :=
    (Nat.le_of_lt_succ (lt_of_not_ge (mt (pr.pow_dvd_iff_le_factorization pos).mpr no))).trans
      ((pr.pow_dvd_iff_le_factorization pm).mp (yes.trans (dvd_mul_right _ _)))
  have s (p : ℕ) [Fact p.Prime] (R : Sylow p G) (a : Nat.card R.toSubgroup ∣ m) :
      n.factorization p ≤ m.factorization p :=
    ((Fact.out : p.Prime).pow_dvd_iff_le_factorization pm).mp
      ((R.pow_dvd_card_of_pow_dvd_card ((Fact.out : p.Prime).pow_dvd_iff_le_factorization pos |>.mpr le_rfl)).trans a)
  apply (Nat.factorization_le_iff_dvd pos pm).mp
  intro p
  by_cases hp : p.Prime
  · by_cases d : p ∣ n
    · have hi := bound p hp d
      interval_cases p <;> first
        | exact ((by decide : ¬ Nat.Prime _) hp).elim
        | exact b 2 3 hp two (by decide)
        | exact b 5 2 hp five (by decide)
        | exact s 3 P (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        | exact s 7 Q (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    rw [Nat.factorization_eq_zero_of_not_dvd d]; exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

-- 25 が群の位数を割り、位数25の元がなければ、位数600の倍数となる部分群を得る。
theorem sl3FiveBlockDiv (hp : sl3Primitive G) (no : ¬ sl3HasOrder G 25)
    (d : 25 ∣ Nat.card G) : 600 ∣ Nat.card G := by
  obtain ⟨_,⟨H,le,_,a,_⟩,_⟩ := sl3RepeatedPair hp (p:=5) (.inl rfl) (sl3SquareLarge d no)
  exact a.trans (card_dvd_of_le le)

-- シロー7部分群が位数49で50個なら、中心化群はその部分群に一致する。
-- 正規化群による自己同型の個数は42を割るため、群の位数は8の倍数にならない。
theorem sl3NotFifty [IsSimpleGroup G] (hp : sl3Primitive G) (no : ¬ sl3HasOrder G 25)
    (Q : Sylow 7 G) (q : Nat.card Q.toSubgroup = 49) (m : Nat.card (Sylow 7 G) = 50) :
    False := by
  let H := Q.toSubgroup
  let N := normalizer (Q : Set G)
  let C := centralizer (Q : Set G)
  have reg : sl3RegularPrime G 7 := sl3RegularOfDistinct (by decide : 0 < 7) (sl3Theorem38Seven hp)
  have : IsCyclic H := by
    by_contra nc
    apply sl3Theorem38Seven hp
    let K := H.map G.subtype
    have k : Nat.card K = 7^2 := (card_map_of_injective G.subtype_injective).trans q
    have exp (x : SL3C) (hx : x ∈ K) : x^7 = 1 := by
      obtain ⟨a,ha,rfl⟩ := hx
      let u : H := ⟨a,ha⟩
      have dv := orderOf_dvd_natCard u
      rw [show Nat.card H = 49 from q] at dv
      have ne : orderOf u ≠ 49 := fun e => nc (isCyclic_of_orderOf_eq_card u (e.trans q.symm))
      have d : orderOf u ∣ 7 := by
        obtain ⟨j,hj,e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7) (m:=2)).mp dv
        interval_cases j <;> rw [e] at ne ⊢ <;> first | decide | contradiction
      have e : orderOf (G.subtype a) = orderOf u := orderOf_injective (G.subtype.comp H.subtype)
        (G.subtype_injective.comp H.subtype_injective) u
      exact orderOf_dvd_iff_pow_eq_one.mp (e ▸ d : orderOf (G.subtype a) ∣ 7)
    obtain ⟨a,ha,ne,r⟩ := sl3RepeatedMultiplier (p:=7) K k exp
    exact ⟨a,map_subtype_le H ha,orderOf_eq_prime (exp a ha) ne,r⟩
  have low : H ≤ C := fun b hb => mem_centralizer_iff.mpr fun a ha =>
    congrArg Subtype.val (mul_comm' (⟨a,ha⟩ : H) ⟨b,hb⟩)
  have eq := Subgroup.eq_of_le_of_card_ge low (sl3RegularCentralBound reg Q (by rw [m,q]))
  have k := Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective H.normalizerMonoidHom)
  rw [normalizerMonoidHom_ker,← index,← relIndex,IsCyclic.card_mulAut,show Nat.card H = 49 from q] at k
  change C.relIndex N ∣ Nat.totient 49 at k
  rw [← eq,show Nat.totient 49 = 42 by decide] at k
  have t := C.relIndex_mul_card N
  rw [inf_eq_left.mpr (show C ≤ N from centralizer_le_normalizer _),← eq,show Nat.card H = 49 from q] at t
  have i := N.index_mul_card
  rw [show N.index = 50 from Q.card_eq_index_normalizer.symm.trans m] at i
  have d := sl3FiveBlockDiv hp no ((by decide : 25 ∣ 50).trans (by rw [← i]; exact dvd_mul_right _ _))
  have hi : Nat.card G ∣ 50*(42*49) := by
    rw [← i,← t]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right k _)
  exact (by decide : ¬ 600 ∣ 50*(42*49)) (d.trans hi)

-- 位数25を排除しておけば、位数49の元の排除を外部に仮定する必要はない。
set_option maxRecDepth 4096 in
theorem sl3NoFortyNine [IsSimpleGroup G] [Group.IsPerfect G] (hp : sl3Primitive G)
    (z : sl3Scalars G = ⊥) (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card G) (no : ¬ sl3HasOrder G 25) : ¬ 49 ∣ Nat.card G := by
  intro d
  let P : Sylow 3 G := Classical.arbitrary _
  let Q : Sylow 7 G := Classical.arbitrary _
  obtain ⟨i,hi⟩ := P.isPGroup.exists_card_eq
  obtain ⟨j,hj⟩ := Q.isPGroup.exists_card_eq
  have low : 2 ≤ j := by
    have a := Q.pow_dvd_card_of_pow_dvd_card (show 7^2 ∣ Nat.card G from d)
    rw [hj] at a
    by_contra! h
    interval_cases j <;> contradiction
  let u := Nat.card (Sylow 3 G)
  let v := Nat.card (Sylow 7 G)
  have t := sl3ThreeSevenBound P Q bound two (sl3No125 no)
  have a : P.toSubgroup.index ∣ 200*7^j := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.card_pos (α:=P.toSubgroup))
    rw [P.toSubgroup.card_mul_index,← hj,mul_left_comm]
    exact t
  have b : Q.toSubgroup.index ∣ 200*3^i := by
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.card_pos (α:=Q.toSubgroup))
    rw [Q.toSubgroup.index_mul_card,← hi,mul_assoc]
    exact t
  have dv : v ∣ 200*3^i := Q.card_dvd_index.trans b
  have hv : 4 < v := (sl3SylowFilter ((by decide : 7 ∣ 49).trans d) Q).1
  have rv : 7^j ∣ v-1 := by
    rw [← hj]
    exact sl3RegularCount (sl3RegularOfDistinct (by decide : 0 < 7) (sl3Theorem38Seven hp)) Q
  have three : 3 ∣ Nat.card G := by
    by_contra h
    have e : i = 0 := by
      by_contra he
      exact h ((dvd_pow_self 3 he).trans (hi ▸ P.toSubgroup.card_subgroup_dvd_card))
    rw [e,pow_zero,mul_one] at dv
    have top := Nat.le_of_dvd (by decide : 0 < 200) dv
    have table : ∀ m : Fin 201, 4 < m.val → m.val ∣ 200 → 49 ∣ m.val-1 → 25 ∣ m.val := by decide
    have w : 25 ∣ v := table ⟨v,by omega⟩ hv dv ((pow_dvd_pow 7 low).trans rv)
    have k := sl3FiveBlockDiv hp no (w.trans (Q.card_dvd_index.trans Q.toSubgroup.index_dvd_card))
    exact h ((by decide : 3 ∣ 600).trans k)
  have du : u ∣ 100*7^j := by
    have w := (index_dvd_of_le (sl3ThreeLe z P)).trans a
    rw [sl3ThreeCentralIndex z three] at w
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [← mul_assoc]
    exact w
  have hu : 4 < u := (sl3SylowFilter three P).1
  have ru : 3^i ∣ u-1 := by rw [← hi]; exact sl3ThreeCount z P
  obtain ⟨eq,h|⟨e,f,_⟩⟩ := sl3CountSevenTable low hu hv du dv ru rv
  · rw [eq] at hj
    exact sl3NotFifty hp no Q hj h
  · rw [e] at hi
    exact sl3ThreeNotRegular28 z two three P hi f

-- 位数49の元も存在しない。
theorem sl3NoOrder49 [IsSimpleGroup G] [Group.IsPerfect G] (hp : sl3Primitive G)
    (z : sl3Scalars G = ⊥) (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card G) (no : ¬ sl3HasOrder G 25) : ¬ sl3HasOrder G 49 := by
  rintro ⟨g,hg,e⟩
  exact sl3NoFortyNine hp z bound two no (e.symm.dvd.trans (G.orderOf_dvd_natCard hg))
end
