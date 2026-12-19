import Mathlib.GroupTheory.Sylow
import SL3.Common.NormalReduction

/-! §3.5 p.50. 位数8の基本アーベル2群は SL(3,ℂ) にもその射影像にも入らない。 -/
open Matrix Module Subgroup
noncomputable section

-- 指定された各行列が符号を除いて固定するベクトルの集合を定める。
def sl3SignedVectors (s : Set SL3C) : Set Vec3C :=
  {v | ∀ g ∈ s, g.val *ᵥ v = v ∨ g.val *ᵥ v = -v}

-- 互いに可換で二乗が単位行列になる有限個の行列について、共通の符号付き固有ベクトルが全空間を張る。
theorem sl3SignSpan (s : Set SL3C) (hf : s.Finite) (hs : ∀ g ∈ s, g^2 = 1)
    (hc : ∀ g ∈ s, ∀ h ∈ s, g*h = h*g) :
    Submodule.span ℂ (sl3SignedVectors s) = ⊤ := by
  induction s, hf using Set.Finite.induction_on with
  | empty => simp [sl3SignedVectors]
  | @insert g s _ _ ih =>
    have sub : s ⊆ insert g s := Set.subset_insert _ _
    have e := ih (fun x hx => hs x (sub hx)) (fun x hx y hy => hc x (sub hx) y (sub hy))
    rw [← top_le_iff,← e,Submodule.span_le]
    intro v hv
    let u := g.val *ᵥ v
    have gg : g.val *ᵥ u = v := by
      unfold u
      rw [mulVec_mulVec,← SpecialLinearGroup.coe_mul,← sq,hs g (.inl rfl)]
      simp
    have hu (h : SL3C) (hh : h ∈ s) : h.val *ᵥ u = g.val *ᵥ (h.val *ᵥ v) := by
      unfold u
      rw [mulVec_mulVec,mulVec_mulVec,← SpecialLinearGroup.coe_mul,← SpecialLinearGroup.coe_mul,
        hc h (sub hh) g (.inl rfl)]
    have plus : v+u ∈ sl3SignedVectors (insert g s) := by
      rintro h (rfl|hh)
      · left; rw [mulVec_add,gg]; exact add_comm _ _
      rw [mulVec_add,hu h hh]
      rcases hv h hh with k|k
      · left; rw [k]
      · right; rw [k,mulVec_neg,neg_add]
    have minus : v-u ∈ sl3SignedVectors (insert g s) := by
      rintro h (rfl|hh)
      · right; rw [mulVec_sub,gg,neg_sub]
      rw [mulVec_sub,hu h hh]
      rcases hv h hh with k|k
      · left; rw [k]
      · right; rw [k,mulVec_neg]; change -v - -u = _; abel
    have m := Submodule.add_mem _ (Submodule.subset_span (R := ℂ) plus)
      (Submodule.subset_span (R := ℂ) minus)
    have eq : v+u+(v-u) = (2:ℂ) • v := by rw [two_smul]; abel
    rw [eq] at m
    simpa using Submodule.smul_mem _ ((2:ℂ)⁻¹) m

-- 全元の二乗が単位元である有限群の作用を符号の変更だけで表す基底を取る。
theorem sl3SignedBasis (K : Subgroup SL3C) [Finite K] (h : ∀ g ∈ K, g^2 = 1) :
    ∃ b : SL3Basis, ∀ i, b i ∈ sl3SignedVectors K := by
  have comm (g : SL3C) (hg : g ∈ K) (u : SL3C) (hu : u ∈ K) : g*u = u*g := by
    have inv (x : SL3C) (hx : x ∈ K) : x⁻¹ = x :=
      inv_eq_of_mul_eq_one_right (by rw [← sq,h x hx])
    rw [← inv (g*u) (K.mul_mem hg hu),_root_.mul_inv_rev,inv g hg,inv u hu]
  have sp := sl3SignSpan K (Set.toFinite _) h comm
  obtain ⟨s,hs,he,li⟩ := exists_linearIndependent ℂ (sl3SignedVectors K)
  have fin := li.finite
  let := Fintype.ofFinite s
  have e : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : s → Vec3C)) := by
    rw [Subtype.range_coe,he,sp]
  let B := Basis.mk li e
  have card : Fintype.card s = 3 := by
    rw [← finrank_eq_card_basis B]; simp [Vec3C]
  refine ⟨B.reindex (Fintype.equivFinOfCardEq card),fun i => ?_⟩
  rw [Basis.reindex_apply,Basis.mk_apply]
  exact hs (Subtype.property _)


-- SL(3, ℂ) の有限部分群で全元の二乗が単位元なら位数は高々 4 である。
theorem sl3TwoRank (K : Subgroup SL3C) [Finite K] (h : ∀ g ∈ K, g^2 = 1) :
    Nat.card K ≤ 4 := by
  classical
  obtain ⟨b,hb⟩ := sl3SignedBasis K h
  let sign (g : K) (i : Fin 3) := if g.val.val *ᵥ b i = b i then (1:ℂ) else -1
  have ev (g : K) (i : Fin 3) : g.val.val *ᵥ b i = sign g i • b i := by
    unfold sign
    split
    · next e => rw [e,one_smul]
    · next e => rw [neg_one_smul]; exact (hb i _ g.property).resolve_left e
  obtain ⟨P,he⟩ := sl3Coordinates b
  have diag (g : K) : (P*g.val*P⁻¹).val = diagonal (sign g) := by
    ext i j
    rw [he,ev,map_smul,Pi.smul_apply,Basis.equivFun_self,diagonal_apply]
    by_cases e : i = j
    · simp [e]
    simp [e,Ne.symm e]
  have prod (g : K) : sign g 0 * sign g 1 * sign g 2 = 1 := by
    have hd := (P*g.val*P⁻¹).property
    rw [diag,det_diagonal] at hd
    simpa [Fin.prod_univ_succ,mul_assoc] using hd
  let tag (g : K) (i : Fin 3) := decide (g.val.val *ᵥ b i = b i)
  let f : K → Bool × Bool := fun g => (tag g 0,tag g 1)
  have inj : Function.Injective f := by
    intro g k eq
    have same (i : Fin 3) (e : tag g i = tag k i) : sign g i = sign k i := by
      simp [tag] at e
      simp [sign,e]
    have a := same 0 (congrArg Prod.fst eq)
    have c := same 1 (congrArg Prod.snd eq)
    have d := prod g
    rw [a,c] at d
    have z : sign g 2 = sign k 2 :=
      mul_left_cancel₀ (left_ne_zero_of_mul_eq_one d) (d.trans (prod k).symm)
    have e : sign g = sign k := by funext i; fin_cases i <;> assumption
    apply Subtype.ext
    apply (MulAut.conj P).injective
    exact Subtype.ext ((diag g).trans (by rw [e,← diag]; rfl))
  simpa using Nat.card_le_card_of_injective f inj

-- 全元の二乗が単位元となる位数 8 の部分群を持たないという条件を定める。
def sl3NoEight (H : Type) [Group H] : Prop :=
  ∀ L : Subgroup H, Nat.card L = 8 → (∀ g ∈ L, g^2 = 1) → False

/-- 商で位数8の基本アーベル群を仮定し、その逆像から位数8の部分群を取る。
中心の位数が3なので、この部分群上では商写像の核は自明。 -/
theorem sl3ProjectiveNoEight (G : Subgroup SL3C) [Finite G] :
    sl3NoEight (G ⧸ sl3Scalars G) := by
  intro L card exp
  let q := QuotientGroup.mk' (sl3Scalars G)
  let M := L.comap q
  have d := Subgroup.card_map_dvd M q
  rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) L,card] at d
  obtain ⟨K,hk,le⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two M
    (show 2^3 ∣ Nat.card M from d)
  have bound (g : G) (hg : g ∈ K) : g.val^2 = 1 := by
    have e : g^2 ∈ sl3Scalars G := (QuotientGroup.eq_one_iff _).mp
      (show q (g^2) = 1 by rw [map_pow]; exact exp _ (le hg))
    have c : (g.val^2)^3 = 1 := by
      have t : (⟨g.val^2,e⟩ : sl3Center)^Nat.card sl3Center = 1 := pow_card_eq_one'
      rw [sl3Center_card] at t
      have u := congrArg sl3Center.subtype t
      rw [map_pow,map_one] at u
      exact u
    have k : (⟨g,hg⟩ : K)^Nat.card K = 1 := pow_card_eq_one'
    rw [hk,show 2^3 = (8:ℕ) by decide] at k
    let f := G.subtype.comp K.subtype
    have eight := congrArg f k
    rw [map_pow,map_one] at eight
    change g.val^8 = 1 at eight
    rw [show 8 = 2 * (3+1) by decide,pow_mul,pow_succ (g.val^2),c,one_mul] at eight
    exact eight
  have : Finite (K.map G.subtype) := Set.finite_coe_iff.mpr
    ((Set.toFinite (K : Set G)).image G.subtype)
  have bad := sl3TwoRank (K.map G.subtype) (by rintro _ ⟨g,hg,rfl⟩; exact bound _ hg)
  rw [Subgroup.card_map_of_injective G.subtype_injective,hk] at bad
  contradiction

end
