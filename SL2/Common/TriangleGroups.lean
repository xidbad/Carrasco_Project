import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! # §§2.5–2.7　球面三角群の位数の評価と置換群との比較

位数 n の回転 x と半回転 y に対して (xy)³ = 1 を用いる。
以下、p は巡回部分群 ⟨x⟩ の自明な左剰余類、q,a,b,… はその軌道の点。
-/

open MulAction Equiv

noncomputable section

variable {G : Type} [Group G]

/-- 三角群の関係式を満たす2元の生成する群の位数を、巡回部分群の剰余類で抑える。 -/
def triangle_Bound (n k : ℕ) : Prop := ∀ {G : Type} [Group G] (x y : G),
  x^n = 1 → y^2 = 1 → (x*y)^3 = 1 →
  ∀ {T : Type} [MulAction G T] (p : T), x • p = p →
  ∃ V : Set T, V.Finite ∧ V.ncard ≤ k ∧ p ∈ V ∧
    Set.MapsTo (x • ·) V V ∧ Set.MapsTo (y • ·) V V

-- 剰余類の個数と生成元の冪の関係から二元生成部分群の位数を k n 以下に抑える。
theorem triangle_bound {n k : ℕ} (hn : 0 < n) (h : triangle_Bound n k) (x y : G)
    (hx : x^n = 1) (hy : y^2 = 1) (ht : (x*y)^3 = 1) :
    0 < Nat.card (Subgroup.closure {x,y}) ∧ Nat.card (Subgroup.closure {x,y}) ≤ k*n := by
  let H := Subgroup.closure ({x,y} : Set G)
  let a : H := ⟨x,Subgroup.subset_closure (by simp)⟩
  let b : H := ⟨y,Subgroup.subset_closure (by simp)⟩
  let P := Subgroup.zpowers a
  let p : H ⧸ P := QuotientGroup.mk (1 : H)
  have hax : a^n = 1 := Subtype.ext hx
  have hp : a • p = p := by
    change (QuotientGroup.mk (a * 1) : H ⧸ P) = _
    rw [mul_one]
    exact QuotientGroup.eq.mpr (by simp [P])
  obtain ⟨V,hf,hk,hp',ha,hb⟩ := h a b hax (Subtype.ext hy) (Subtype.ext ht) p hp
  have hu : (Set.univ : Set (H ⧸ P)) ⊆ V := by
    intro z _
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
    have hg : g • p ∈ V := by
      have hm (r : G) (hr : r ∈ ({x,y} : Set G)) :
          Set.MapsTo ((⟨r,Subgroup.subset_closure hr⟩ : H) • ·) V V := by
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl
        · exact ha
        · exact hb
      refine Subgroup.closure_induction_left (p := fun w hw => (⟨w,hw⟩ : H) • p ∈ V)
        (by change (1 : H) • p ∈ V; simpa using hp') ?_ ?_ g.property
      · intro r hr w hw ih
        change ((⟨r,Subgroup.subset_closure hr⟩ : H) * (⟨w,hw⟩ : H)) • p ∈ V
        rw [mul_smul]
        exact hm r hr ih
      · intro r hr w hw ih
        let u : H := ⟨r,Subgroup.subset_closure hr⟩
        obtain ⟨t,ht',he⟩ := ((hf.injOn_iff_bijOn_of_mapsTo (hm r hr)).mp
          (MulAction.injective u).injOn).surjOn ih
        change (u⁻¹ * (⟨w,hw⟩ : H)) • p ∈ V
        change u • t = _ at he
        rw [mul_smul,← he,inv_smul_smul]
        exact ht'
    change (QuotientGroup.mk (g * 1) : H ⧸ P) ∈ V at hg
    simpa using hg
  have hq := Set.ncard_le_ncard hu hf
  rw [Set.ncard_univ] at hq
  have : Finite (H ⧸ P) := Set.finite_univ_iff.mp (hf.subset hu)
  have hd := orderOf_dvd_of_pow_eq_one hax
  change 0 < Nat.card H ∧ Nat.card H ≤ k*n
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup P,show Nat.card P = orderOf a from Nat.card_zpowers _]
  exact ⟨Nat.mul_pos Nat.card_pos (Nat.pos_of_dvd_of_pos hd hn),
    Nat.mul_le_mul (hq.trans hk) (Nat.le_of_dvd hn hd)⟩

variable {T : Type} [MulAction G T] {x y : G}

-- y² = 1 なら y を2回作用させると元の点に戻る。
lemma triangle_square (hy : y^2 = 1) (p : T) : y • y • p = p := by
  rw [← mul_smul,← sq,hy,one_smul]

-- (xy)³ = 1 なら xy を3回作用させると元の点に戻る。
lemma triangle_cycle (ht : (x*y)^3 = 1) (p : T) :
    x • y • x • y • x • y • p = p := by
  simpa only [pow_succ,pow_zero,mul_one,mul_smul,one_smul] using
    (show (x*y)^3 • p = p by rw [ht,one_smul])

-- xⁿ = 1 なら x の n 乗はすべての点を固定する。
lemma triangle_close_cycle {n : ℕ} (hx : x^n = 1) (p : T) : x^n • p = p := by rw [hx,one_smul]

-- xy の3周期と既知の像から y が b を c に移すことを導く。
lemma triangle_edge (ht : (x*y)^3 = 1) {p a b c : T}
    (hp : x • y • p = a) (ha : x • y • a = b) (hc : x • c = p) : y • b = c := by
  have h := triangle_cycle ht p
  rw [hp,ha] at h
  exact MulAction.injective x (h.trans hc.symm)

-- y² = 1 のもとで y が u を v に移せば v を u に戻す。
lemma triangle_flip (hy : y^2 = 1) {u v : T} (h : y • u = v) : y • v = u := by
  rw [← h,triangle_square hy]

-- x の固定点 p と x で yp に移る点 d に対して yxy が p を d に移すことを示す。
lemma triangle_link (hy : y^2 = 1) (ht : (x*y)^3 = 1) {p d : T}
    (hp : x • p = p) (hd : x • d = y • p) : y • x • y • p = d := by
  have h := triangle_cycle ht p
  exact MulAction.injective x ((triangle_flip hy (MulAction.injective x (h.trans hp.symm))).symm.trans hd.symm)

/-- (3,2,3) 型の剰余類を 4 個以下の代表で覆う。 -/
theorem triangle_bound3 : triangle_Bound 3 4 := by
  intro G _ x y hx hy ht T _ p hp
  let q := y • p
  let a := x • q
  let b := x • a
  have hq : y • q = p := triangle_square hy p
  have hxb : x • b = q := by
    simpa only [pow_succ,pow_zero,mul_smul,one_smul] using triangle_close_cycle hx q
  have ha : y • a = b := triangle_link hy ht hp hxb
  have hb := triangle_flip hy ha
  let f : Fin 4 → T := ![p,q,a,b]
  refine ⟨Set.range f,Set.finite_range _,?_,⟨0,rfl⟩,?_,?_⟩
  · simpa [Nat.card_coe_set_eq] using (Finite.card_range_le f)
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0,hp.symm⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨1,hxb.symm⟩
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨1,rfl⟩
    · exact ⟨0,hq.symm⟩
    · exact ⟨3,ha.symm⟩
    · exact ⟨2,hb.symm⟩

/-- (4,2,3) 型の剰余類を 6 個以下の代表で覆う。 -/
theorem triangle_bound4 : triangle_Bound 4 6 := by
  intro G _ x y hx hy ht T _ p hp
  let q := y • p
  let a := x • q
  let b := x • a
  let c := x • b
  have hq : y • q = p := triangle_square hy p
  have hxc : x • c = q := by
    simpa only [pow_succ,pow_zero,mul_smul,one_smul] using triangle_close_cycle hx q
  have ha : y • a = c := triangle_link hy ht hp hxc
  have hc := triangle_flip hy ha
  let r := y • b
  have hr : y • r = b := triangle_square hy b
  have hm : x • y • c = b := by rw [hc]
  have hxr : x • r = r :=
    (triangle_flip hy (triangle_edge ht hm (show x • y • b = x • r from rfl) (show x • b = c from rfl))).symm
  let f : Fin 6 → T := ![p,q,a,b,c,r]
  refine ⟨Set.range f,Set.finite_range _,?_,⟨0,rfl⟩,?_,?_⟩
  · simpa [Nat.card_coe_set_eq] using (Finite.card_range_le f)
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0,hp.symm⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨1,hxc.symm⟩
    · exact ⟨5,hxr.symm⟩
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨1,rfl⟩
    · exact ⟨0,hq.symm⟩
    · exact ⟨4,ha.symm⟩
    · exact ⟨5,rfl⟩
    · exact ⟨2,hc.symm⟩
    · exact ⟨3,hr.symm⟩

/-- (5,2,3) 型の剰余類を 12 個以下の代表で覆う。 -/
theorem triangle_bound5 : triangle_Bound 5 12 := by
  intro G _ x y hx hy ht T _ p hp
  let q := y • p
  let a := x • q
  let b := x • a
  let c := x • b
  let d := x • c
  have hq : y • q = p := triangle_square hy p
  have hxd : x • d = q := by
    simpa only [pow_succ,pow_zero,mul_smul,one_smul] using triangle_close_cycle hx q
  have ha : y • a = d := triangle_link hy ht hp hxd
  have hd := triangle_flip hy ha
  let r := y • b
  have hr : y • r = b := triangle_square hy b
  have hm : x • y • d = b := by rw [hd]
  have hxr : x • r = y • c :=
    (triangle_flip hy (triangle_edge ht hm (show x • y • b = x • r from rfl) (show x • c = d from rfl))).symm
  let s := y • c
  let t := x • s
  let u := x • t
  let v := x • u
  let w := y • u
  have hs : y • s = c := triangle_square hy c
  have hw : y • w = u := triangle_square hy u
  have hxv : x • v = r := by
    have h := triangle_close_cycle hx r
    simp only [pow_succ,pow_zero,mul_smul,one_smul] at h
    rw [hxr] at h
    exact h
  have hv : y • v = t := by
    have h := triangle_cycle ht c
    change x • y • x • y • t = c at h
    have h' : y • (x • y • t) = b := MulAction.injective x h
    exact (by rw [← (show y • t = v from MulAction.injective x
      ((triangle_flip hy h').symm.trans hxv.symm)),triangle_square hy])
  have ht' := triangle_flip hy hv
  have hxw : x • w = w :=
    (triangle_flip hy (triangle_edge ht (show x • y • v = u by rw [hv])
      (show x • y • u = x • w from rfl) (show x • u = v from rfl))).symm
  let f : Fin 12 → T := ![p,q,a,b,c,d,r,s,t,u,v,w]
  refine ⟨Set.range f,Set.finite_range _,?_,⟨0,rfl⟩,?_,?_⟩
  · simpa [Nat.card_coe_set_eq] using (Finite.card_range_le f)
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0,hp.symm⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨1,hxd.symm⟩
    · exact ⟨7,hxr.symm⟩
    · exact ⟨8,rfl⟩
    · exact ⟨9,rfl⟩
    · exact ⟨10,rfl⟩
    · exact ⟨6,hxv.symm⟩
    · exact ⟨11,hxw.symm⟩
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨1,rfl⟩
    · exact ⟨0,hq.symm⟩
    · exact ⟨5,ha.symm⟩
    · exact ⟨6,rfl⟩
    · exact ⟨7,rfl⟩
    · exact ⟨2,hd.symm⟩
    · exact ⟨3,hr.symm⟩
    · exact ⟨4,hs.symm⟩
    · exact ⟨10,ht'.symm⟩
    · exact ⟨11,rfl⟩
    · exact ⟨8,hv.symm⟩
    · exact ⟨9,hw.symm⟩

/-- 同じ三角群の関係式を満たす二つの生成系を直積で比較する。 -/
theorem triangle_compare {L : Type} [Group L] {n k : ℕ} (hn : 0 < n) (h : triangle_Bound n k)
    {x y : G} {a b : L} (hx : x^n = 1) (hy : y^2 = 1) (ht : (x*y)^3 = 1)
    (ha : a^n = 1) (hb : b^2 = 1) (hc : (a*b)^3 = 1)
    (hG : Nat.card (Subgroup.closure {x,y}) = k*n)
    (hL : Nat.card (Subgroup.closure {a,b}) = k*n) :
    Nonempty (Subgroup.closure {x,y} ≃* Subgroup.closure {a,b}) := by
  let H := Subgroup.closure ({(x,a),(y,b)} : Set (G × L))
  obtain ⟨hp,hle⟩ := triangle_bound hn h (x,a) (y,b) (Prod.ext hx ha) (Prod.ext hy hb) (Prod.ext ht hc)
  have : Finite H := Nat.finite_of_card_ne_zero hp.ne'
  let f := MonoidHom.fst G L
  let g := MonoidHom.snd G L
  have hf : H.map f = Subgroup.closure {x,y} := by
    unfold H
    rw [MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]
    rfl
  have hg : H.map g = Subgroup.closure {a,b} := by
    unfold H
    rw [MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]
    rfl
  rw [← hf] at hG ⊢
  rw [← hg] at hL ⊢
  have he : Nat.card H = k*n := le_antisymm hle
    (hG ▸ Nat.card_le_card_of_surjective _ (f.subgroupMap_surjective H))
  exact ⟨(MulEquiv.ofBijective (f.subgroupMap H)
    ((Nat.bijective_iff_surjective_and_card _).mpr
      ⟨f.subgroupMap_surjective H,he.trans hG.symm⟩)).symm.trans
    (MulEquiv.ofBijective (g.subgroupMap H) ((Nat.bijective_iff_surjective_and_card _).mpr
      ⟨g.subgroupMap_surjective H,he.trans hL.symm⟩))⟩

/-- 異なる共役元を数えて逆向きの不等式を得る。 -/
theorem triangle_lower [Finite G] {x y : G} {n : ℕ} (ho : orderOf x = n)
    (l : List G) (hm : ∀ g ∈ l, g ∈ Subgroup.closure ({x,y} : Set G))
    (hd : (l.map (fun g => g*x*g⁻¹)).Nodup) :
    l.length * n ≤ Nat.card (Subgroup.closure {x,y}) := by
  classical
  let H := Subgroup.closure ({x,y} : Set G)
  let a : H := ⟨x,Subgroup.subset_closure (by simp)⟩
  let V := Subgroup.zpowers a
  let _ := Fintype.ofFinite (H ⧸ V)
  let f : H ⧸ V → G := Quotient.lift (fun z : H => z.val*x*z.val⁻¹) (by
    intro g h he
    have hh : g⁻¹*h ∈ V := (QuotientGroup.eq).mp (Quotient.sound he)
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hh
    have h' : h = g*a^i := by rw [hi,mul_inv_cancel_left]
    rw [h']
    change _ = g.val * x^i * x * (g.val * x^i)⁻¹
    rw [mul_assoc g.val (x^i) x, ((Commute.refl x).zpow_left i).eq]
    group)
  have hl : (l.map (fun g => g*x*g⁻¹)).toFinset ⊆ (Set.range f).toFinset := by
    intro g hg
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    exact Set.mem_toFinset.mpr ⟨QuotientGroup.mk (⟨r,hm r hr⟩ : H),rfl⟩
  have hc := Finset.card_le_card hl
  rw [List.toFinset_card_of_nodup hd,List.length_map,Set.toFinset_card,
    ← Nat.card_eq_fintype_card] at hc
  have ha : Nat.card V = n := by
    rw [show V = Subgroup.zpowers a from rfl,Nat.card_zpowers,← orderOf_injective H.subtype H.subtype_injective]
    exact ho
  change _ ≤ Nat.card H
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup V,ha]
  exact Nat.mul_le_mul_right _ (hc.trans (Finite.card_range_le f))

end
