import SL3.Section3_5.Transfer288
import SL3.Section3_7.OrderClassification

/-! §3.7　射影像の位数による分類。群全体の位数制限を課さず、各単純商を調べる。 -/
open Subgroup
noncomputable section

-- H の射影像は G の射影像の部分群なので、その位数は G の射影像の位数を割る。
theorem sl3ProjectiveDvd {H G : Subgroup SL3C} (le : H ≤ G) :
    Nat.card (H ⧸ sl3Scalars H) ∣ Nat.card (G ⧸ sl3Scalars G) := by
  change ((sl3Scalars G).comap (inclusion le)).index ∣ (sl3Scalars G).index
  rw [index_comap]
  exact relIndex_dvd_index_of_normal _ _

-- 射影像の位数の約数 d を調べる。既知の範囲外では、シローの必要条件に反する素因数を探す。
def sl3OrderSieve (n : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ n → ¬ sl3KnownOrder d →
    ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ ∀ m : ℕ, ¬ sl3SylowTest d p m

-- 判定済みの位数では、全ての約数が同じ範囲にある。
theorem sl3KnownOrder.sieve {n : ℕ} (h : sl3KnownOrder n) (pos : 0 < n) : sl3OrderSieve n :=
  fun _ d bad => (bad (h.of_dvd d pos)).elim

-- シローの判定を通過する完全単純群の位数は既知の範囲に入る。
theorem sl3OrderSieve.simple {n : ℕ} (h : sl3OrderSieve n)
    {Γ : Type} [Group Γ] [Finite Γ] [IsSimpleGroup Γ] [Group.IsPerfect Γ]
    (d : Nat.card Γ ∣ n) : sl3KnownOrder (Nat.card Γ) := by
  by_contra bad
  obtain ⟨p,pr,dv,fail⟩ := h _ d bad
  have : Fact p.Prime := ⟨pr⟩
  exact fail _ (sl3SylowFilter dv (Classical.arbitrary _))

-- 射影像の位数が判定条件を満たす場合、残り得る完全中心拡大は位数1080のものだけである。
theorem sl3ProjectiveReduction (G : Subgroup SL3C) [Finite G]
    (h : sl3OrderSieve (Nat.card (G ⧸ sl3Scalars G)))
    (matchL : ∀ H : Subgroup SL3C, H ≤ G → Finite H → sl3Primitive H → sl3Center ≤ H →
      IsSimpleGroup (H ⧸ sl3Scalars H) → Group.IsPerfect H →
      Nat.card (H ⧸ sl3Scalars H) = 360 → sl3JKL H) :
    sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G := by
  by_cases hp : sl3Primitive G
  · refine .inr (.inr (sl3PrimitiveLocal G hp ?_ ?_))
    · intro H le fin prim simple perf
      apply sl3KnownSimple prim
      apply h.simple
      have d := sl3ProjectiveDvd le
      change (sl3Scalars H).index ∣ _ at d
      rwa [sl3SimpleScalars prim,index_bot] at d
    · intro H le fin prim z simple perf
      have nine := sl3PerfectCenterOrder z
      rcases sl3KnownSimpleOrder (h.simple (sl3ProjectiveDvd le)) with e|e|e|e|e
      · rw [e] at nine; contradiction
      · rw [e] at nine; contradiction
      · exact (sl3Not288 e).elim
      · exact matchL H le fin prim z simple perf e
      · exact (sl3Cole e (sl3ProjectiveNoEight H)).elim
  exact (sl3Section37_nonprimitive G hp).imp_right Or.inl

-- 射影像の位数が360の倍数でなければ位数1080の中心拡大も現れない。
theorem sl3Classification_of_sieve (G : Subgroup SL3C) [Finite G]
    (h : sl3OrderSieve (Nat.card (G ⧸ sl3Scalars G)))
    (no : ¬ 360 ∣ Nat.card (G ⧸ sl3Scalars G)) :
    sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G := by
  apply sl3ProjectiveReduction G h
  intro H le _ _ _ _ _ c
  have d := sl3ProjectiveDvd le
  rw [c] at d
  exact (no d).elim

-- 射影像の位数が360未満なら、中心の有無にかかわらず分類できる。
theorem sl3Classification_projective_lt360 (G : Subgroup SL3C) [Finite G]
    (h : Nat.card (G ⧸ sl3Scalars G) < 360) :
    sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G := by
  have k : sl3KnownOrder (Nat.card (G ⧸ sl3Scalars G)) := .inl (by omega)
  exact sl3Classification_of_sieve G (k.sieve Nat.card_pos)
    (fun d => (not_le.mpr h) (Nat.le_of_dvd Nat.card_pos d))

-- 中心を含む群では位数1080未満の全ての場合が従う。
theorem sl3Classification_center_lt1080 (G : Subgroup SL3C) [Finite G]
    (z : sl3Center ≤ G) (h : Nat.card G < 1080) :
    sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G := by
  apply sl3Classification_projective_lt360
  rw [sl3CentralOrder G z] at h
  change Nat.card (G ⧸ sl3Center.subgroupOf G) < 360
  omega


-- 5以上の素数冪が群の位数を割り、対応するシロー部分群を十分な個数だけ
-- 持てない場合、群は可約または非原始であり (A)–(D) に分類される。
theorem sl3Classification_largePrimePart (G : Subgroup SL3C) [Finite G] {p a : ℕ}
    (pr : p.Prime) (big : 5 ≤ p) (ha : 0 < a) (d : p^a ∣ Nat.card G)
    (small : Nat.card G < p^a * (p^a + 1)) : sl3AB G ∨ sl3CDTypes G :=
  sl3Section37_nonprimitive G (fun hp => (not_le.mpr small) (sl3PrimePartLower hp pr big ha d))

-- 判定は約数に引き継がれる。
theorem sl3OrderSieve.of_dvd {a b : ℕ} (h : sl3OrderSieve b) (d : a ∣ b) : sl3OrderSieve a :=
  fun k hk => h k (hk.trans d)

-- p が余因子 n より大きければ、p を含む約数ではシロー p 部分群の個数が1に限られる。
theorem sl3OrderSieve.mul_prime_pow {n p : ℕ} (h : sl3OrderSieve n)
    (pos : 0 < n) (pr : p.Prime) (lt : n < p) (a : ℕ) : sl3OrderSieve (n*p^a) := by
  intro d dv bad
  by_cases pd : p ∣ d
  · refine ⟨p,pr,pd,?_⟩
    intro m test
    have r := test.2.1
    have co : Nat.Coprime m p := (pr.coprime_iff_not_dvd.mpr (by
      intro e
      rw [Nat.mod_eq_zero_of_dvd e] at r
      contradiction)).symm
    have dm := (co.pow_right a).dvd_of_dvd_mul_right
      (((dvd_mul_right m p).trans test.2.2.1).trans dv)
    rw [Nat.mod_eq_of_lt ((Nat.le_of_dvd pos dm).trans_lt lt)] at r
    exact (by decide : ¬ 4 < 1) (r ▸ test.1)
  exact h d (((pr.coprime_iff_not_dvd.mpr pd).symm.pow_right a).dvd_of_dvd_mul_right dv) bad

-- 位数が n p^a の約数で、n は360未満かつ素数 p より小さく p > 5 なら分類できる。
theorem sl3Classification_largePrime (G : Subgroup SL3C) [Finite G] {n p a : ℕ}
    (pr : p.Prime) (big : 5 < p) (lt : n < p) (small : n < 360) (pos : 0 < n)
    (dv : Nat.card G ∣ n*p^a) : sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G := by
  have d : Nat.card (G ⧸ sl3Scalars G) ∣ n*p^a := (sl3Scalars G).index_dvd_card.trans dv
  have k : sl3KnownOrder n := .inl (by omega)
  apply sl3Classification_of_sieve G (((k.sieve pos).mul_prime_pow pos pr lt a).of_dvd d)
  have co : Nat.Coprime 360 p := (pr.coprime_iff_not_dvd.mpr (by
    rw [show 360 = 2^3 * 3^2 * 5 by decide,pr.dvd_mul,pr.dvd_mul]
    have low (r : ℕ) (a : 0 < r) (b : r ≤ 5) (e : p ∣ r) : False := by
      have := Nat.le_of_dvd a e
      omega
    rintro ((e|e)|e)
    · exact low 2 (by decide) (by decide) (pr.dvd_of_dvd_pow e)
    · exact low 3 (by decide) (by decide) (pr.dvd_of_dvd_pow e)
    · exact low 5 (by decide) (by decide) e)).symm
  intro e
  have := Nat.le_of_dvd pos ((co.pow_right a).dvd_of_dvd_mul_right (e.trans d))
  omega

-- 原始完全単純群では16が位数を割らなければ H または I に共役である。
theorem sl3SimpleHIOfOrderBounds {G : Subgroup SL3C} [Finite G] [IsSimpleGroup G]
    [Group.IsPerfect G] (hp : sl3Primitive G)
    (two : ¬ 16 ∣ Nat.card G) : sl3HI G := by
  have b := sl3SimpleBoundsNumerical sl3SimpleNot504 hp two
  rcases sl3Page48 G (sl3SimpleScalars hp) b with c|c
  · obtain ⟨P,h⟩ := sl3Simple60 G hp c
    exact ⟨P,.inl h⟩
  obtain ⟨P,h⟩ := sl3Simple168 G hp c
  exact ⟨P,.inr h⟩

-- 243が位数を割っても、位数27の元がなく他の三つの倍数を除けば分類できる。
theorem sl3Classification_of_three_part (G : Subgroup SL3C) [Finite G]
    (two : ¬ 16 ∣ Nat.card G)
    (center : sl3Center ≤ G → (243 ∣ Nat.card G → ¬ sl3HasOrder G 27) ∧ ¬ 405 ∣ Nat.card G ∧
      ¬ 567 ∣ Nat.card G ∧ ¬ 1080 ∣ Nat.card G) :
    sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G := by
  by_cases hp : sl3Primitive G
  · refine .inr (.inr (sl3PrimitiveLocal G hp ?_ ?_))
    · intro H le fin prim simple perf
      have d := card_dvd_of_le le
      exact sl3SimpleHIOfOrderBounds prim
        (fun h => two (h.trans d))
    intro H le fin prim z simple perf
    exfalso
    obtain ⟨h243,h405,h567,h1080⟩ := center (z.trans le)
    have d := card_dvd_of_le le
    have t := sl3CentralOrder H z
    have q : Nat.card (H ⧸ sl3Scalars H) ∣ Nat.card G :=
      (sl3Scalars H).index_dvd_card.trans d
    have small : ¬ 27 ∣ Nat.card (H ⧸ sl3Scalars H) := by
      intro h
      have a : 81 ∣ Nat.card H := by rw [t]; exact Nat.mul_dvd_mul_left 3 h
      have ex : ∃ p ∈ ({5,7} : Set ℕ), p ∣ Nat.card H := by
        by_cases large : 243 ∣ Nat.card H
        · exact sl3CentralFiveOrSevenOfNo27 prim z (fun b => two (b.trans d)) h
            (fun ⟨g,hg,o⟩ => h243 (large.trans d) ⟨g,le hg,o⟩)
        exact sl3CentralFiveOrSeven prim z (fun b => two (b.trans d)) h large
      obtain ⟨p,hp,m⟩ := ex
      rcases (show p = 5 ∨ p = 7 by simpa using hp) with rfl|rfl
      · exact h405 (((by decide : Nat.Coprime 81 5).mul_dvd_of_dvd_of_dvd a m).trans d)
      exact h567 (((by decide : Nat.Coprime 81 7).mul_dvd_of_dvd_of_dvd a m).trans d)
    have n := sl3CentralNumerical prim z (fun h => two (h.trans q)) small
    rcases sl3SmallCentralOrder _ (sl3PerfectCenterOrder z) (.inr n) with k|k
    · apply h1080
      rw [t,k] at d
      exact d
    exact sl3Cole k (sl3ProjectiveNoEight H)
  exact (sl3Section37_nonprimitive G hp).imp_right Or.inl

-- 中心を含む場合にも、81の倍数のうち243、405、567の倍数だけを追加で除けばよい。
theorem sl3Classification_of_refined_order_bounds (G : Subgroup SL3C) [Finite G]
    (two : ¬ 16 ∣ Nat.card G)
    (center : sl3Center ≤ G → ¬ 243 ∣ Nat.card G ∧ ¬ 405 ∣ Nat.card G ∧
      ¬ 567 ∣ Nat.card G ∧ ¬ 1080 ∣ Nat.card G) :
    sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G := by
  apply sl3Classification_of_three_part G two
  intro z
  exact ⟨fun d => ((center z).1 d).elim,(center z).2⟩

-- 16が位数を割らず、さらに中心を含む場合は81と1080も位数を割らなければ分類できる。
theorem sl3Classification_of_order_bounds (G : Subgroup SL3C) [Finite G]
    (two : ¬ 16 ∣ Nat.card G)
    (center : sl3Center ≤ G → ¬ 81 ∣ Nat.card G ∧ ¬ 1080 ∣ Nat.card G) :
    sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G := by
  apply sl3Classification_of_refined_order_bounds G two
  intro z
  obtain ⟨a,b⟩ := center z
  exact ⟨fun h => a ((by decide : 81 ∣ 243).trans h),
    fun h => a ((by decide : 81 ∣ 405).trans h),
    fun h => a ((by decide : 81 ∣ 567).trans h),b⟩

-- 中心を含まない場合または27が位数を割らない場合、2部分の制限だけで分類できる。
theorem sl3Classification_of_odd_bounds (G : Subgroup SL3C) [Finite G]
    (two : ¬ 16 ∣ Nat.card G)
    (center : ¬ sl3Center ≤ G ∨ ¬ 27 ∣ Nat.card G) :
    sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G := by
  apply sl3Classification_of_order_bounds G two
  intro z
  have no := center.resolve_left (not_not.mpr z)
  exact ⟨fun d => no ((by decide : 27 ∣ 81).trans d),
    fun d => no ((by decide : 27 ∣ 1080).trans d)⟩

-- 旧来の局所条件を課した場合も同じ結論が従う。
theorem sl3Classification_of_local_bounds (G : Subgroup SL3C) [Finite G]
    (_bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card G) (_five : 21 ∣ Nat.card G → ¬ sl3HasOrder G 25)
    (center : sl3Center ≤ G → ¬ 81 ∣ Nat.card G ∧ ¬ 945 ∣ Nat.card G ∧ ¬ 1080 ∣ Nat.card G) :
    sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G :=
  sl3Classification_of_order_bounds G two (fun z => ⟨(center z).1,(center z).2.2⟩)

-- 位数25の元がなければ局所条件が成り立つ。
theorem sl3Classification_of_prime_bounds (G : Subgroup SL3C) [Finite G]
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card G) (five : ¬ sl3HasOrder G 25)
    (center : sl3Center ≤ G → ¬ 81 ∣ Nat.card G ∧ ¬ 945 ∣ Nat.card G ∧ ¬ 1080 ∣ Nat.card G) :
    sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G :=
  sl3Classification_of_local_bounds G bound two (fun _ => five) center

-- 位数が525の倍数でなければ、元の位数を調べずに分類できる。
theorem sl3Classification_of_divisibility (G : Subgroup SL3C) [Finite G]
    (bound : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (two : ¬ 16 ∣ Nat.card G) (no : ¬ 525 ∣ Nat.card G)
    (center : sl3Center ≤ G → ¬ 81 ∣ Nat.card G ∧ ¬ 945 ∣ Nat.card G ∧ ¬ 1080 ∣ Nat.card G) :
    sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G := by
  apply sl3Classification_of_local_bounds G bound two _ center
  rintro d ⟨x,hx,o⟩
  exact no ((by decide : Nat.Coprime 21 25).mul_dvd_of_dvd_of_dvd d
    (o.symm.dvd.trans (G.orderOf_dvd_natCard hx)))

end
