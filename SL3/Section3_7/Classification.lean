import SL3.Section3_4.Icosahedral
import SL3.Section3_4.Klein168
import SL3.Section3_4.SmallSimple
import SL3.Section3_5.CentralBounds
import SL3.Section3_5.Cole
import SL3.Section3_5.ElementaryTwo
import SL3.Section3_5.SimpleOrders
import SL3.Section3_5.SimpleQuotient
import SL3.Section3_5.ValentinerTwo
import SL3.Section3_6.NormalExtension
import SL3.Section3_6.ValentinerPerfect
import SL3.Section3_6.ValentinerClassification

/-! §3.7 pp.52–53. A–D は無条件。原始群の同定に必要な命題を分離する。 -/
noncomputable section

-- 基底を選んで A 型または B 型に移せることを表す。
def sl3AB (G : Subgroup SL3C) := sl3UpToBasis G (fun K => sl3TypeA K ∨ sl3TypeB K)
-- 基底を選んで C 型または D 型に移せることを表す。
def sl3CDTypes (G : Subgroup SL3C) := sl3UpToBasis G (fun K => sl3TypeC K ∨ sl3TypeD K)
-- E、F、G のいずれかに共役であることを表す。
def sl3EFG (G : Subgroup SL3C) := sl3UpToBasis G (fun K => K = sl3E ∨ K = sl3F ∨ K = sl3G)
-- H または I に共役であることを表す。
def sl3HI (G : Subgroup SL3C) := sl3UpToBasis G (fun K => K = sl3H ∨ K = sl3I)
-- J、K、L のいずれかに共役であることを表す。
def sl3JKL (G : Subgroup SL3C) := sl3UpToBasis G (fun K => K = sl3J ∨ K = sl3K ∨ K = sl3L)
-- 例外群 E から L のいずれかに共役であることを表す。
def sl3Exceptional (G : Subgroup SL3C) := sl3EFG G ∨ sl3HI G ∨ sl3JKL G

-- 有限可約群は基底変換で A 型または B 型に移る。
theorem sl3Section37_reducible (G : Subgroup SL3C) [Finite G] (h : sl3Reducible G) :
    sl3AB G := sl3Section31 G (sl3Theorem34 G h)

-- 原始的でない有限群は基底変換で A 型から D 型のいずれかに移る。
theorem sl3Section37_nonprimitive (G : Subgroup SL3C) [Finite G] (h : ¬ sl3Primitive G) :
    sl3AB G ∨ sl3CDTypes G := by
  rcases sl3WeakClassification G with r|m|⟨p,_⟩
  · exact .inl (sl3Section37_reducible G r)
  · exact .inr (sl3ImprimitiveClassification G m)
  · exact (h p).elim

/-- §3.7. 可解群については (A)–(G) への分類に追加の仮定は要らない。 -/
theorem sl3Classification_solvable (G : Subgroup SL3C) [Finite G] [Group.IsSolvable G] :
    sl3AB G ∨ sl3CDTypes G ∨ sl3EFG G := by
  by_cases h : sl3Primitive G
  · exact .inr (.inr (sl3Section33 h (sl3PrimitiveSolvable h)))
  exact (sl3Section37_nonprimitive G h).imp_right Or.inl

/-- 定理32の3変数の既約な場合。有限 p 群は原始群になれない。 -/
theorem sl3PrimePower {p : ℕ} [Fact p.Prime] (G : Subgroup SL3C) [Finite G]
    (h : IsPGroup p G) : ¬ sl3Primitive G := by
  intro hp
  have := h.isNilpotent
  obtain ⟨P,e⟩ := sl3Section33 hp (sl3PrimitiveSolvable hp)
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp h
  have eq : Nat.card (sl3Conjugate G P) = Nat.card G :=
    Subgroup.card_map_of_injective (MulAut.conj P).injective
  rw [hn] at eq
  have bad (a : ℕ) (h2 : 2 ∣ a) (h3 : 3 ∣ a) (u : a = p^n) : False := by
    rw [u] at h2 h3
    have b := (Nat.prime_two.dvd_of_dvd_pow h2)
    have c := (Nat.prime_three.dvd_of_dvd_pow h3)
    have hp' := (Fact.out : p.Prime)
    have t := (hp'.eq_one_or_self_of_dvd 2 b).resolve_left (by decide)
    have s := (hp'.eq_one_or_self_of_dvd 3 c).resolve_left (by decide)
    omega
  rcases e with e|e|e
  · rw [e,sl3E_card] at eq; exact bad _ (by decide) (by decide) eq
  · rw [e,sl3F_card] at eq; exact bad _ (by decide) (by decide) eq
  · rw [e,sl3G_card] at eq; exact bad _ (by decide) (by decide) eq

-- 単純な原始群のスカラー部分群は自明である。
theorem sl3SimpleScalars {G : Subgroup SL3C} (hp : sl3Primitive G) [IsSimpleGroup G] :
    sl3Scalars G = ⊥ := by
  rcases Subgroup.Normal.eq_bot_or_eq_top (sl3Scalars G) with e|e
  · exact e
  exact (sl3Primitive_nonscalar hp (Subgroup.subgroupOf_eq_top.mp e)).elim

/-- §§3.4–3.5 の位数制約と表現の同定をまとめた命題。 -/
structure SL3PrimitiveCases : Prop where
  simpleInputs : ∀ G : Subgroup SL3C, Finite G → sl3Primitive G → IsSimpleGroup G →
    Group.IsPerfect G → sl3Scalars G = ⊥ → SL3SimpleInputs G
  centralInputs : ∀ G : Subgroup SL3C, Finite G → sl3Primitive G →
    sl3Center ≤ G → IsSimpleGroup (G ⧸ sl3Scalars G) → Group.IsPerfect G →
    SL3CentralRestrictions G
  central360 : ∀ G : Subgroup SL3C, Finite G → sl3Primitive G →
    sl3Center ≤ G → IsSimpleGroup (G ⧸ sl3Scalars G) → Group.IsPerfect G →
    Nat.card (G ⧸ sl3Scalars G) = 360 →
    ∀ P : SL3C, sl3E ≤ sl3Conjugate G P →
    ∀ x ∈ sl3Conjugate G P, x ∉ sl3E → x^2 ∈ Subgroup.zpowers sl3V →
      x ∈ Subgroup.normalizer (Subgroup.zpowers sl3V : Set SL3C) → Commute x sl3MinusSwap →
      ∃ Q : SL3C, sl3E ≤ sl3Conjugate sl3L Q ∧ x ∈ sl3Conjugate sl3L Q

/-- 定理36、定理43、商の位数が360の場合の共役性。 -/
theorem sl3PrimitiveCases : SL3PrimitiveCases where
  simpleInputs G _ _ _ _ _ := sl3TwoInputs G
  centralInputs G _ _ _ _ _ :=
    ⟨sl3TwoInputs G, sl3NormalTwentySeven, sl3Theorem43⟩
  central360 G _ _ z _ _ size P le x hx _ _ _ _ := by
    obtain ⟨Q,e⟩ := sl3Central360 z size P le
    exact ⟨Q,e ▸ le,e ▸ hx⟩

/-- p.48 の位数制約を定理35、36、39の入力から導く。 -/
theorem SL3PrimitiveCases.simpleBounds (cases : SL3PrimitiveCases) (G : Subgroup SL3C)
    [Finite G] (hp : sl3Primitive G) [IsSimpleGroup G] [Group.IsPerfect G]
    (z : sl3Scalars G = ⊥) : SL3SimpleBounds G :=
  sl3SimpleBoundsOfInputs hp (cases.simpleInputs G inferInstance hp inferInstance inferInstance z)

/-- p.50 の位数制約。完全単純商では216の分岐も不要になる。 -/
theorem SL3PrimitiveCases.centralBounds (cases : SL3PrimitiveCases) (G : Subgroup SL3C)
    [Finite G] (hp : sl3Primitive G) (le : sl3Center ≤ G)
    [IsSimpleGroup (G ⧸ sl3Scalars G)] [Group.IsPerfect G] :
    Nat.card (G ⧸ sl3Scalars G) ∣ 360 ∨ Nat.card (G ⧸ sl3Scalars G) ∣ 504 :=
  sl3CentralDivisors hp le (cases.centralInputs G inferInstance hp le inferInstance inferInstance)

-- SL3PrimitiveCases を仮定し、有限完全単純原始群を H 型または I 型に分類する。
theorem sl3Section34 (cases : SL3PrimitiveCases) (G : Subgroup SL3C)
    [Finite G] [IsSimpleGroup G] [Group.IsPerfect G] (hp : sl3Primitive G) : sl3HI G := by
  have z := sl3SimpleScalars hp
  rcases sl3Page48 G z (cases.simpleBounds G hp z) with e|e
  · obtain ⟨P,h⟩ := sl3Simple60 G hp e
    exact ⟨P,.inl h⟩
  · obtain ⟨P,h⟩ := sl3Simple168 G hp e
    exact ⟨P,.inr h⟩

-- SL3PrimitiveCases のもとで、中心を含みスカラー商が単純な有限完全原始群を L に共役で移す。
theorem sl3Section35 (cases : SL3PrimitiveCases) (G : Subgroup SL3C)
    [Finite G] [Group.IsPerfect G] (hp : sl3Primitive G) (le : sl3Center ≤ G)
    [IsSimpleGroup (G ⧸ sl3Scalars G)] : sl3UpToBasis G (fun K => K = sl3L) := by
  have nine := sl3PerfectCenterOrder le
  rcases sl3SmallCentralOrder _ nine (.inr (cases.centralBounds G hp le)) with e|e
  · obtain ⟨P,a⟩ := sl3ValentinerSylow le e
    have c : Nat.card G = 1080 := (sl3CentralOrder G le).trans (by rw [e])
    obtain ⟨x,hx,ne,s,n⟩ := sl3ValentinerTwo a
      ((Subgroup.card_map_of_injective (MulAut.conj P).injective).trans c)
    obtain ⟨Q,u,m⟩ := cases.central360 G inferInstance hp le inferInstance inferInstance e P a
      x hx ne s n (sl3ValentinerSwap n)
    exact sl3ValentinerMatch c a u ⟨x,hx,m,ne⟩
  · exact (sl3Cole e (sl3ProjectiveNoEight G)).elim

/-- §3.6. 既約非原始な正規部分群を持つ場合を先に分けた後では、
真の正規部分群の型から新しい型は生じない。 -/
theorem sl3Section36 {G : Subgroup SL3C} [Finite G] (hp : sl3Primitive G)
    (m : ¬ sl3HasNormal G sl3Imprimitive)
    (n : sl3HasNormal G sl3Exceptional) : sl3JKL G := by
  obtain ⟨N,hn,_,ht,t⟩ := n
  rcases t with ⟨P,e⟩|⟨P,e⟩|⟨P,e⟩
  · exfalso
    apply m
    apply sl3NormalHessian hp N (P := P)
    · rcases e with e|e|e <;> rw [e]
      · exact sl3HessianChain.2.2.1
      · exact sl3HessianChain.2.2.1.trans sl3HessianChain.2.2.2
    · rcases e with e|e|e <;> rw [e]
      · exact sl3HessianChain.2.2.1.trans sl3HessianChain.2.2.2
      · exact sl3HessianChain.2.2.2
  · exact ⟨P,(sl3NormalHI N ht P e).imp_right Or.inl⟩
  · exact (ht (sl3NoNormalJKL N P e)).elim

-- G の部分群のうち、完全で単純またはスカラー商が単純な原始群だけを調べれば十分である。
theorem sl3PrimitiveLocal (G : Subgroup SL3C) [Finite G] (hp : sl3Primitive G)
    (simple : ∀ H : Subgroup SL3C, H ≤ G → Finite H → sl3Primitive H →
      IsSimpleGroup H → Group.IsPerfect H → sl3HI H)
    (central : ∀ H : Subgroup SL3C, H ≤ G → Finite H → sl3Primitive H → sl3Center ≤ H →
      IsSimpleGroup (H ⧸ sl3Scalars H) → Group.IsPerfect H → sl3JKL H) :
    sl3Exceptional G := by
  by_cases m : sl3HasNormal G sl3Imprimitive
  · exact .inl (sl3Section33 hp m)
  by_cases n : sl3HasNormal G sl3Primitive
  · obtain ⟨N,hn,hb,ht,hp'⟩ := n
    have : Finite (N.map G.subtype) := Set.finite_coe_iff.mpr
      ((Set.toFinite (N : Set G)).image G.subtype)
    exact .inr (.inr (sl3Section36 hp m
      ⟨N,hn,hb,ht,sl3PrimitiveLocal (N.map G.subtype) hp'
        (fun H le => simple H (le.trans (Subgroup.map_subtype_le N)))
        (fun H le => central H (le.trans (Subgroup.map_subtype_le N)))⟩))
  have perfect := sl3PrimitivePerfect hp m n
  rcases sl3WeakClassification G with r|i|⟨_,r|i|p|s⟩
  · exact (hp.1 r).elim
  · exact (hp.2 i.2).elim
  · obtain ⟨le,hs,_⟩ := sl3SimpleQuotient hp m n r
    exact .inr (.inr (central G le_rfl inferInstance hp le hs perfect))
  · exact (m i).elim
  · exact (n p).elim
  · exact .inr (.inl (simple G le_rfl inferInstance hp s perfect))
termination_by Nat.card G
decreasing_by
  rw [Subgroup.card_map_of_injective G.subtype_injective]
  have hlt := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr ht)
  rwa [Subgroup.card_top] at hlt

-- SL3PrimitiveCases を仮定し、有限原始群を例外群 E から L のいずれかに帰着する。
theorem sl3PrimitiveReduction (cases : SL3PrimitiveCases) (G : Subgroup SL3C)
    [Finite G] (hp : sl3Primitive G) : sl3Exceptional G := by
  apply sl3PrimitiveLocal G hp
  · intro H _ fin prim simpH perf
    exact sl3Section34 cases H prim
  · intro H _ fin prim le simpH perf
    obtain ⟨P,e⟩ := sl3Section35 cases H prim le
    exact ⟨P,.inr (.inr e)⟩

-- SL3PrimitiveCases を仮定し、SL(3, ℂ) の有限部分群を共役を除いて A 型から L 型に分類する。
theorem sl3Classification_of_primitiveCases (cases : SL3PrimitiveCases)
    (G : Subgroup SL3C) [Finite G] :
    sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G := by
  by_cases hp : sl3Primitive G
  · exact .inr (.inr (sl3PrimitiveReduction cases G hp))
  exact (sl3Section37_nonprimitive G hp).imp_right Or.inl

/-- Carrasco 第3章。SL(3, ℂ) の任意の有限部分群は (A)–(L) のいずれかに共役。 -/
theorem sl3Classification (G : Subgroup SL3C) [Finite G] :
    sl3AB G ∨ sl3CDTypes G ∨ sl3Exceptional G :=
  sl3Classification_of_primitiveCases sl3PrimitiveCases G

end
