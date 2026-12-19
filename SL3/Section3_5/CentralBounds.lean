import SL3.Section3_4.NormalPowers
import SL3.Section3_4.OrbitThirtyFive
import SL3.Section3_4.ThreePrimeBound
import SL3.Section3_4.ScalarCube
import SL3.Section3_5.SixtyThree

/-! §3.5 p.50. 単純商の位数に対する制限を、個々の素因数と元の位数から導く。 -/
open Subgroup
noncomputable section

-- 商の位数が27の倍数なら、中心を含む位数81の部分群に修正版を適用する。
theorem sl3CentralThree {G : Subgroup SL3C} [Finite G] (z : sl3Center ≤ G)
    (d : 27 ∣ Nat.card (G ⧸ sl3Scalars G)) : sl3HasOrder G 27 ∨ sl3ContainsU G := by
  have c := sl3CentralOrder G z
  have big : 3^4 ∣ Nat.card G := by
    rw [c]; exact Nat.mul_dvd_mul_left 3 d
  obtain ⟨H,h,a,b⟩ := Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_three
    (show Nat.card sl3Center ∣ 3^4 by rw [sl3Center_card]; decide) big z
  have := sl3FiniteCard h (by decide)
  rcases sl3EightyOne h a with ⟨g,hg,t⟩|u
  · exact .inl ⟨g,b hg,t⟩
  obtain ⟨P,m⟩ := sl3UOfScalarCube a u
  exact .inr ⟨P,Subgroup.map_mono b m⟩

-- 2 部分の位数が高々8なら、27の倍数である完全単純群の位数には
-- 3を超える素因数が必要。そうでなければ Sylow 3 部分群の個数は4以下になる。
theorem sl3CentralLargePrime {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    [Group.IsPerfect Γ] (d : 27 ∣ Nat.card Γ) (two : ¬ 16 ∣ Nat.card Γ) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ Nat.card Γ := by
  by_contra! no
  have low := Nat.le_of_dvd Nat.card_pos d
  obtain ⟨m,dm,r,_,_,_,l,_⟩ := sl3SylowCount (p:=3) ((by decide : 3 ∣ 27).trans d)
  have hi : 4 < m := l.resolve_right (by omega)
  have rem : m % 3 = 1 := r
  have div : m ∣ 8 := by
    apply (Nat.factorization_le_iff_dvd (by omega : m ≠ 0) (by decide : 8 ≠ 0)).mp
    intro p
    by_cases hp : p.Prime
    · by_cases e : p ∣ m
      · have h : p ≤ 3 := le_of_not_gt (fun gt => no p hp gt (e.trans dm))
        have ne : p ≠ 3 := by intro eq; subst p; omega
        have t : p = 2 := by have := hp.two_le; omega
        subst p
        have f : m.factorization 2 ≤ 3 := Nat.le_of_lt_succ
          (lt_of_not_ge (fun g => two (((Nat.prime_two.pow_dvd_iff_le_factorization
            (show m ≠ 0 by omega)).mpr (show 4 ≤ m.factorization 2 from g)).trans dm)))
        exact f.trans ((Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 8 ≠ 0)).mp
          (by decide : 2^3 ∣ 8))
      rw [Nat.factorization_eq_zero_of_not_dvd e]; exact Nat.zero_le _
    rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  have t := Nat.le_of_dvd (by decide : 0 < 8) div
  interval_cases m <;> contradiction

-- 完全群の単純商では正規 p 部分群の像が消える。
theorem sl3CentralNormalPower {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]
    [IsSimpleGroup (G ⧸ sl3Scalars G)] {p : ℕ} [Fact p.Prime] {x : SL3C}
    (h : sl3NormalPower G p x) : x ∈ sl3Center := by
  obtain ⟨N,n,t,y,hy,rfl⟩ := h
  let q := QuotientGroup.mk' (sl3Scalars G)
  have := n.map q (QuotientGroup.mk'_surjective _)
  have e := sl3SimpleNormalP (N.map q) (t.map q)
  have m : q y ∈ N.map q := mem_map_of_mem q hy
  rw [e,mem_bot] at m
  exact (QuotientGroup.eq_one_iff y).mp m

theorem sl3CentralTwoPower {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]
    [IsSimpleGroup (G ⧸ sl3Scalars G)] {x : SL3C} (h : sl3NormalPower G 2 x) : x = 1 := by
  have m := sl3CentralNormalPower h
  have := sl3FiniteCard sl3Center_card (by decide)
  have d := sl3Center.orderOf_dvd_natCard m
  rw [sl3Center_card] at d
  obtain ⟨N,n,t,y,hy,rfl⟩ := h
  obtain ⟨k,hk⟩ := t (⟨y,hy⟩ : N)
  have a : orderOf (G.subtype y) ∣ 2^k := orderOf_dvd_iff_pow_eq_one.mpr
    (congrArg (G.subtype.comp N.subtype) hk)
  exact orderOf_eq_one_iff.mp ((Nat.prime_three.eq_one_or_self_of_dvd _ d).resolve_right
    (fun e => by rw [e] at a; exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow a)))

-- 5と7のどちらでも割り切れない群の位数の約数は216を割る。
theorem sl3CentralIndex216 {G : Subgroup SL3C} [Finite G] (z : sl3Center ≤ G)
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card (G ⧸ sl3Scalars G))
    (three : ¬ 27 ∣ Nat.card (G ⧸ sl3Scalars G))
    {i : ℕ} (di : i ∣ Nat.card G) (no5 : ¬ 5 ∣ i) (no7 : ¬ 7 ∣ i) : i ∣ 216 := by
  have c := sl3CentralOrder G z
  have ipos : i ≠ 0 := by
    intro e
    rw [e,zero_dvd_iff] at di
    exact Nat.card_pos.ne' di
  apply (Nat.factorization_le_iff_dvd ipos (by decide)).mp
  intro p
  by_cases pr : p.Prime
  · by_cases h : p ∣ i
    · have l := bound p pr (h.trans di)
      have lim (k : ℕ) (no : ¬ p^(k+1) ∣ Nat.card G) (yes : p^k ∣ 216) :
          i.factorization p ≤ Nat.factorization 216 p :=
        (Nat.le_of_lt_succ (lt_of_not_ge (fun a => no
          (((pr.pow_dvd_iff_le_factorization ipos).mpr a).trans di)))).trans
          ((pr.pow_dvd_iff_le_factorization (by decide : 216 ≠ 0)).mp yes)
      have choices : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
        interval_cases p <;> first | decide | contradiction
      rcases choices with rfl|rfl|rfl|rfl
      · exact lim 3 (fun a => two ((by decide : Nat.Coprime 16 3).dvd_of_dvd_mul_left
          (by rw [← c]; exact a))) (by decide)
      · exact lim 3 (fun a => three (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
          (by rw [← c]; exact a))) (by decide)
      · exact (no5 h).elim
      exact (no7 h).elim
    rw [Nat.factorization_eq_zero_of_not_dvd h]; exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ pr]; exact Nat.zero_le _

-- 系40の位数35の場合。二つのシロー部分群の個数が一致するとき、
-- 216の約数で35を法として1に合同な候補は1と36だけである。
set_option maxRecDepth 4096 in
theorem sl3CentralNo35 {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]
    (hp : sl3Primitive G) (z : sl3Center ≤ G)
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card (G ⧸ sl3Scalars G))
    (three : ¬ 27 ∣ Nat.card (G ⧸ sl3Scalars G)) : ¬ sl3HasOrder G 35 := by
  rintro ⟨x,hx,ox⟩
  let g : G := ⟨x,hx⟩
  have o : orderOf g = 35 := (orderOf_injective G.subtype G.subtype_injective g).symm.trans ox
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 5 G := Classical.arbitrary _
  let Q : Sylow 7 G := Classical.arbitrary _
  have a : 5 ∣ orderOf g := by rw [o]; decide
  have b : 7 ∣ orderOf g := by rw [o]; decide
  have u := a.trans (orderOf_dvd_natCard g)
  have v := b.trans (orderOf_dvd_natCard g)
  have r : sl3RegularPrime G 5 := sl3RegularOfDistinct (by decide) (sl3Theorem38Five hp)
  have s : sl3RegularPrime G 7 := sl3RegularOfDistinct (by decide) (sl3Theorem38Seven hp)
  have eq := sl3CommonOrderCount r s g a b
  have m := sl3CentralIndex216 z bound two three
    (P.card_dvd_index.trans P.toSubgroup.index_dvd_card)
    (fun h => P.not_dvd_index (h.trans P.card_dvd_index))
    (fun h => Q.not_dvd_index ((eq ▸ h : 7 ∣ Nat.card (Sylow 7 G)).trans Q.card_dvd_index))
  have t := (P.dvd_card_of_dvd_card u).trans (sl3RegularCount r P)
  have w := (Q.dvd_card_of_dvd_card v).trans (sl3RegularCount s Q)
  rw [← eq] at w
  have lo : 1 < Nat.card (Sylow 5 G) := by
    rw [P.card_eq_index_normalizer]
    exact one_lt_index_of_ne_top (fun e => sl3PrimeSylowNotNormal hp (by decide) u P
      (normalizer_eq_top_iff.mp e))
  have tab : ∀ k : Fin 217, 1 < k.val → k.val ∣ 216 → 5 ∣ k.val-1 → 7 ∣ k.val-1 →
      k.val = 36 := by decide
  exact sl3No35At36 hp (tab ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 216) m)⟩ lo m t w) g o

-- 5 と 7 の一方しか現れなければ、対応するシロー部分群の指数は216を割る。
-- 位数がその素数の平方以上ではシロー部分群が一意になり、単純商の仮定に反する。
set_option maxRecDepth 4096 in
theorem sl3CentralNoSquare {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]
    [IsSimpleGroup (G ⧸ sl3Scalars G)] (hp : sl3Primitive G) (z : sl3Center ≤ G)
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card (G ⧸ sl3Scalars G))
    (three : ¬ 27 ∣ Nat.card (G ⧸ sl3Scalars G))
    (both : ¬ 35 ∣ Nat.card (G ⧸ sl3Scalars G))
    (q : ℕ) (hq : q = 5 ∨ q = 7) : ¬ q^2 ∣ Nat.card G := by
  intro d
  have : Fact q.Prime := ⟨by rcases hq with rfl|rfl <;> decide⟩
  let P : Sylow q G := Classical.arbitrary _
  let n := Nat.card (G ⧸ sl3Scalars G)
  have c : Nat.card G = 3*n := sl3CentralOrder G z
  have dq : q ∣ n := (show Nat.Coprime q 3 by rcases hq with rfl|rfl <;> decide).dvd_of_dvd_mul_left
    (by rw [← c]; exact (dvd_pow_self q (by decide : 2 ≠ 0)).trans d)
  let i := P.toSubgroup.index
  have di : i ∣ Nat.card G := P.toSubgroup.index_dvd_card
  have small : i ∣ 216 := by
    apply sl3CentralIndex216 z bound two three di
    · intro h
      have v := (by decide : Nat.Coprime 5 3).dvd_of_dvd_mul_left
        (show 5 ∣ 3*n by rw [← c]; exact h.trans di)
      rcases hq with rfl|rfl
      · exact P.not_dvd_index h
      exact both ((by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd v dq)
    intro h
    have v := (by decide : Nat.Coprime 7 3).dvd_of_dvd_mul_left
      (show 7 ∣ 3*n by rw [← c]; exact h.trans di)
    rcases hq with rfl|rfl
    · exact both ((by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd dq v)
    exact P.not_dvd_index h
  have m := P.card_dvd_index.trans small
  have r := (P.pow_dvd_card_of_pow_dvd_card (show q^2 ∣ Nat.card G from d)).trans
    (sl3RegularCount (sl3RegularOfDistinct (Fact.out : q.Prime).pos (sl3Theorem38Primitive hp q (by simpa using hq))) P)
  have tab : ∀ k : Fin 217, k.val ∣ 216 → q^2 ∣ k.val - 1 → k.val = 1 := by
    rcases hq with rfl|rfl <;> decide
  have one := tab ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 216) m)⟩ m r
  change Nat.card (Sylow q G) = 1 at one
  rw [P.card_eq_index_normalizer] at one
  have norm : P.toSubgroup.Normal := normalizer_eq_top_iff.mp (index_eq_one.mp one)
  have sub : P.toSubgroup ≤ sl3Scalars G := fun x hx =>
    sl3CentralNormalPower (G:=G) (p:=q) (x:=G.subtype x) ⟨_,norm,P.isPGroup,x,hx,rfl⟩
  have lo := card_le_of_le sub
  rw [Nat.card_congr (subgroupOfEquivOfLe z).toEquiv,sl3Center_card] at lo
  have hi := Nat.le_of_dvd Nat.card_pos (P.pow_dvd_card_of_pow_dvd_card
    (show q^2 ∣ Nat.card G from d))
  rcases hq with rfl|rfl <;> omega

-- 上の位数条件のもとで49は群の位数を割らない。
theorem sl3CentralNo49 {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]
    [IsSimpleGroup (G ⧸ sl3Scalars G)] (hp : sl3Primitive G) (z : sl3Center ≤ G)
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card (G ⧸ sl3Scalars G))
    (three : ¬ 27 ∣ Nat.card (G ⧸ sl3Scalars G))
    (both : ¬ 35 ∣ Nat.card (G ⧸ sl3Scalars G)) : ¬ 49 ∣ Nat.card G :=
  sl3CentralNoSquare hp z bound two three both 7 (.inr rfl)

-- 81が位数を割り243が割らない場合には、単純商の素因数を5または7に絞れる。
theorem sl3CentralFiveOrSeven {G : Subgroup SL3C} [Finite G]
    [Group.IsPerfect G] [IsSimpleGroup (G ⧸ sl3Scalars G)]
    (hp : sl3Primitive G) (z : sl3Center ≤ G) (two : ¬ 16 ∣ Nat.card G)
    (d : 27 ∣ Nat.card (G ⧸ sl3Scalars G)) (small : ¬ 243 ∣ Nat.card G) :
    ∃ p ∈ ({5,7} : Set ℕ), p ∣ Nat.card G := by
  have le : Nat.card (G ⧸ sl3Scalars G) ∣ Nat.card G := by
    rw [sl3CentralOrder G z]; exact dvd_mul_left _ _
  obtain ⟨p,pr,gt,m⟩ := sl3CentralLargePrime d (fun h => two (h.trans le))
  have : Fact p.Prime := ⟨pr⟩
  have hi := sl3CenterPrimeBound hp z two small (m.trans le)
  refine ⟨p,?_,m.trans le⟩
  interval_cases p <;> first | decide | contradiction

-- 位数27の元を含まない場合には、243が位数を割っても5または7が位数を割る。
theorem sl3CentralFiveOrSevenOfNo27 {G : Subgroup SL3C} [Finite G]
    [Group.IsPerfect G] [IsSimpleGroup (G ⧸ sl3Scalars G)]
    (hp : sl3Primitive G) (z : sl3Center ≤ G) (two : ¬ 16 ∣ Nat.card G)
    (d : 27 ∣ Nat.card (G ⧸ sl3Scalars G)) (no : ¬ sl3HasOrder G 27) :
    ∃ p ∈ ({5,7} : Set ℕ), p ∣ Nat.card G := by
  have le : Nat.card (G ⧸ sl3Scalars G) ∣ Nat.card G := by
    rw [sl3CentralOrder G z]; exact dvd_mul_left _ _
  obtain ⟨p,pr,gt,m⟩ := sl3CentralLargePrime d (fun h => two (h.trans le))
  have : Fact p.Prime := ⟨pr⟩
  have hi := sl3CenterPrimeOfNo27 hp z two no (m.trans le)
  refine ⟨p,?_,m.trans le⟩
  interval_cases p <;> first | decide | contradiction

-- 外部定理のうち、この節で使用する含意のみを明記する。
structure SL3CentralRestrictions (G : Subgroup SL3C) : Prop extends SL3TwoInputs G where
  thm36Three : ∀ g ∈ G, orderOf g = 27 → sl3NormalPower G 3 (g^3)
  thm43 : ∀ p ∈ ({5,7} : Set ℕ), sl3ContainsU G → sl3HasOrder G p → sl3HasOrder G (9*p)

-- 射影像の位数に対する数値条件から、位数が360または504を割ることを示す。
theorem sl3CentralNumerical {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]
    [IsSimpleGroup (G ⧸ sl3Scalars G)] (hp : sl3Primitive G) (z : sl3Center ≤ G)
    (two : ¬ 16 ∣ Nat.card (G ⧸ sl3Scalars G))
    (three : ¬ 27 ∣ Nat.card (G ⧸ sl3Scalars G)) :
    Nat.card (G ⧸ sl3Scalars G) ∣ 360 ∨ Nat.card (G ⧸ sl3Scalars G) ∣ 504 := by
  let n := Nat.card (G ⧸ sl3Scalars G)
  have pos : n ≠ 0 := Nat.card_pos.ne'
  have le : n ∣ Nat.card G := by rw [sl3CentralOrder G z]; exact dvd_mul_left _ _
  have primes (p : ℕ) (pr : p.Prime) (d : p ∣ Nat.card G) : p ≤ 7 := by
    have : Fact p.Prime := ⟨pr⟩
    apply sl3CenterPrimeBound hp z _ _ d
    · intro h
      rw [sl3CentralOrder G z] at h
      exact two ((by decide : Nat.Coprime 16 3).dvd_of_dvd_mul_left h)
    intro h
    have h : 81 ∣ Nat.card G := (by decide : 81 ∣ 243).trans h
    rw [sl3CentralOrder G z] at h
    exact three (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h)
  have no35 : ¬ 35 ∣ n := fun d => sl3CentralNo35 hp z primes two three
    (sl3Theorem41ThirtyFive hp (d.trans le))
  have no49 := sl3CentralNo49 hp z primes two three no35
  have sq5 : ¬ 25 ∣ n := fun d =>
    sl3CentralNoSquare hp z primes two three no35 5 (.inl rfl) (d.trans le)
  have bound (p k : ℕ) (hp : p.Prime) (a : ¬ p^(k+1) ∣ n) (v : p^k ∣ 2520) :
      n.factorization p ≤ Nat.factorization 2520 p :=
    (Nat.le_of_lt_succ (lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization pos).mpr a))).trans
      ((hp.pow_dvd_iff_le_factorization (by decide : 2520 ≠ 0)).mp v)
  have total : n ∣ 2520 := by
    apply (Nat.factorization_le_iff_dvd pos (by decide)).mp
    intro p
    by_cases h : p.Prime
    · by_cases d : p ∣ n
      · have hp := primes p h (d.trans le)
        interval_cases p <;> first
          | exact ((by decide : ¬ Nat.Prime _) h).elim
          | exact bound 2 3 h two (by decide)
          | exact bound 3 2 h three (by decide)
          | exact bound 5 1 h sq5 (by decide)
          | exact bound 7 1 h (fun d => no49 (d.trans le)) (by decide)
      rw [Nat.factorization_eq_zero_of_not_dvd d]; exact Nat.zero_le _
    rw [Nat.factorization_eq_zero_of_not_prime _ h]; exact Nat.zero_le _
  by_cases seven : 7 ∣ n
  · have five : ¬ 5 ∣ n := fun h => no35
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 7) h seven)
    exact .inr (Nat.Coprime.dvd_of_dvd_mul_right
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr five).symm
      (show n ∣ 504 * 5 from total))
  exact .inl (Nat.Coprime.dvd_of_dvd_mul_right
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr seven).symm
    (show n ∣ 360 * 7 from total))

-- 定理36、系40、定理43の必要な場合から数値条件を導く。
theorem sl3CentralDivisors {G : Subgroup SL3C} [Finite G] [Group.IsPerfect G]
    [IsSimpleGroup (G ⧸ sl3Scalars G)] (hp : sl3Primitive G) (z : sl3Center ≤ G) (b : SL3CentralRestrictions G) :
    Nat.card (G ⧸ sl3Scalars G) ∣ 360 ∨ Nat.card (G ⧸ sl3Scalars G) ∣ 504 := by
  let n := Nat.card (G ⧸ sl3Scalars G)
  have le : n ∣ Nat.card G := by rw [sl3CentralOrder G z]; exact dvd_mul_left _ _
  have two : ¬ 16 ∣ n := by
    intro d
    exact sl3TwoPartOfNormal b.toSL3TwoInputs (fun h => sl3CentralTwoPower h) (d.trans le)
  have no27 : ¬ sl3HasOrder G 27 := by
    rintro ⟨g,hg,ord⟩
    have v := sl3CentralNormalPower (b.thm36Three g hg ord)
    have := sl3FiniteCard sl3Center_card (by decide)
    have u := sl3Center.orderOf_dvd_natCard v
    rw [sl3Center_card] at u
    have q := orderOf_dvd_iff_pow_eq_one.mp u
    rw [← pow_mul,← orderOf_dvd_iff_pow_eq_one,ord] at q
    contradiction
  have three : ¬ 27 ∣ n := by
    intro d
    have u := (sl3CentralThree z d).resolve_left no27
    obtain ⟨p,h,m⟩ := sl3CentralFiveOrSevenOfNo27 hp z
      (sl3TwoPartOfNormal b.toSL3TwoInputs (fun h => sl3CentralTwoPower h)) d no27
    have choice : p = 5 ∨ p = 7 := by simpa using h
    have : Fact p.Prime := ⟨by rcases choice with rfl|rfl <;> decide⟩
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p m
    have o : sl3HasOrder G p := ⟨x.val,x.property,
      (orderOf_injective G.subtype G.subtype_injective x).trans hx⟩
    have v := b.thm43 p h u o
    rcases choice with rfl|rfl
    · exact sl3No45 hp v
    have a : 81 ∣ Nat.card G := by rw [sl3CentralOrder G z]; exact Nat.mul_dvd_mul_left 3 d
    exact sl3No63 hp z (sl3TwoPartOfNormal b.toSL3TwoInputs
      (fun t => sl3CentralTwoPower t)) no27 a v
  exact sl3CentralNumerical hp z two three

end
