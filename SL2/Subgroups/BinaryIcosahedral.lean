import SL2.Subgroups.BinaryDihedral
import SL2.Subgroups.BinaryTetrahedral

/-! Carrasco §2.7. 二項二十面体群の生成行列と部分群。 -/

open MatrixGroups Matrix Complex SpecialLinearGroup

noncomputable section

-- 1 の原始 5 乗根の 3 乗と 2 乗を対角成分とする生成行列 D を定める。
def D : SL(2, ℂ) :=
  let M : Matrix (Fin 2) (Fin 2) ℂ :=  !![(ε 5)^3, 0; 0, (ε 5)^2]
  ⟨M, by
    simp [M, ε]; ring_nf
    rw [← exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_comm, mul_assoc]
    simp
    rw [mul_comm, ← mul_assoc, exp_two_pi_mul_I]⟩

-- 1 の原始 5 乗根のべきの差を用いて生成行列 E を定め、行列式が 1 であることを示す。
def E : SL(2, ℂ) :=
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 : ℂ) / (Real.sqrt 5)) • !![-(ε 5) + (ε 5)^4, (ε 5)^2 - (ε 5)^3; (ε 5)^2 - (ε 5)^3, (ε 5) - (ε 5)^4]
  ⟨M, by
    have hε : (ε 5)^5 = 1 := by
      simp [ε, ← Complex.exp_nat_mul]
      rw [mul_comm]
      simp
    have h : (√5 : ℂ) ^ 2 = 5 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      rw [ofReal_ofNat]
    simp [M]
    ring_nf; field_simp; rw [h]
    rw [show ε 5 ^ 6 = ε 5 by
      calc
        ε 5 ^ 6 = ε 5 ^ 5 * ε 5 := by ring
        _ = 1 * ε 5 := by rw [hε]
        _ = ε 5 := by ring]
    have eps5_cyclotomic :
        1 + ε 5 + (ε 5)^2 + (ε 5)^3 + (ε 5)^4 = 0 := by
      have hpow : (ε 5)^5 = 1 := hε
      have hne : ε 5 ≠ 1 := by
        rw [ε, ne_eq]
        intro neq
        have heq : 5 ∣ 1 := by
          rw [← Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by norm_num)]
          rw [← neq, Nat.cast_one, mul_one, Nat.cast_ofNat]
        norm_num at heq
      have hfactor :
       ((ε 5) - 1) * (1 + ε 5 + (ε 5)^2 + (ε 5)^3 + (ε 5)^4) = 0 :=
      calc
        _ = (ε 5)^5 - 1 := by ring
        _ = 0 := by rw [hpow]; ring
      rcases mul_eq_zero.mp hfactor with h | h
      · exact False.elim (hne (sub_eq_zero.mp h))
      · exact h
    calc
      _ = ε 5 ^ 2 * (5 * ε 5 ^ 3 -(1 + ε 5 + (ε 5)^2 + (ε 5)^3 + (ε 5)^4)) := by ring
      _ = ε 5 ^ 2 * (5 * ε 5 ^ 3 - 0) := by rw [eps5_cyclotomic]
      _ = ε 5 ^ 2 * (5 * ε 5 ^ 3) := by rw [sub_zero]
      _ = 5 * (ε 5 ^ 2 * ε 5 ^ 3) := by ring
      _ = 5 * ε 5 ^ 5 := by ring
      _ = 5 := by rw [hε, mul_one]⟩

/-- 二項二十面体群を生成行列から定める。 -/
def BI120_subgroup : Subgroup SL(2, ℂ) := Subgroup.closure {j, D, E}

-- 二項二十面体群 BI120_subgroup の元全体を集合として表す。
def BI120 : Set SL(2, ℂ) := BI120_subgroup

-- 剰余類の分解に用いる二項二面体群 BD20 を H と略記する。
abbrev H := BD4n_subgroup 5

-- D が二項二面体群の対角生成元 A 5 の符号を反転した行列であることを示す。
lemma D_eq : D = -A 5 := by
  have hz : ε 5 ^ 3 = -ε 10 := by
    unfold ε
    rw [← Complex.exp_nat_mul, ← neg_one_mul, ← exp_pi_mul_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hp : ε 5 ^ 5 = 1 := (Complex.isPrimitiveRoot_exp 5 (by decide)).pow_eq_one
  have hi : ε 5 ^ 2 = -(ε 10)⁻¹ := by
    rw [← inv_neg, ← hz]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add]
    exact hp
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_neg]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [D, A, M, hz, hi]

-- D の 5 乗が単位行列になることを示す。
lemma D_five : D ^ 5 = 1 := by
  rw [D_eq, Odd.neg_pow (by decide : Odd 5), ← h₂ 5 (by decide), j_sq, neg_neg]

-- j と E の積の順序を入れ替えると符号が反転することを示す。
lemma jE : j * E = -(E * j) := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_mul]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [E, j] <;> ring

-- E の逆行列が −E であることから、E の 2 乗が負の単位行列になることを示す。
lemma E_sq : E * E = -1 := by
  have h : E⁻¹ = -E := by
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_neg, Matrix.adjugate_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [E] <;> ring
  have he := mul_inv_cancel E
  rw [h, mul_neg, neg_eq_iff_eq_neg] at he
  exact he

-- H の元は対角または反対角だが、E の第 1 行の両成分は非零である。
lemma E_outside : E ∉ H := by
  have hroot := Complex.isPrimitiveRoot_exp 5 (by decide)
  change IsPrimitiveRoot (ε 5) 5 at hroot
  have hn : ε 5 ≠ 0 := hroot.ne_zero (by decide)
  have hne : ε 5 ^ 4 ≠ ε 5 := by
    intro h
    have h3 : ε 5 ^ 3 = 1 := mul_right_cancel₀ hn (by rw [← pow_succ, h, one_mul])
    exact (by decide : ¬ 5 ∣ 3) ((hroot.pow_eq_one_iff_dvd 3).mp h3)
  have hne' : ε 5 ^ 2 ≠ ε 5 ^ 3 := by
    intro h
    rw [pow_succ (ε 5) 2] at h
    exact hroot.ne_one (by decide) (mul_left_cancel₀ (pow_ne_zero 2 hn) (by rw [← h, mul_one]))
  intro h
  change E ∈ BD4n 5 at h
  rw [binary_dihedral_mem 5 (by decide)] at h
  obtain ⟨k, hk | hk⟩ := h
  all_goals
    obtain ⟨n, hn'⟩ := (show IsOfFinOrder (A 5) from orderOf_pos_iff.mp
      (by rw [show orderOf (A 5) = 10 from orderOf_M 10 (by decide)]; decide)).mem_powers_iff_mem_zpowers.mpr
      (Subgroup.zpow_mem_zpowers (A 5) k)
    rw [← hn'] at hk
  · have he := congrArg (fun g : SL(2, ℂ) => g.val 0 1) hk
    simp only [SpecialLinearGroup.coe_pow] at he
    simp [E, A, M, diagonal_pow, sub_ne_zero.mpr hne'] at he
  · have he := congrArg (fun g : SL(2, ℂ) => g.val 0 0) hk
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_pow] at he
    simp [E, A, M, j, diagonal_pow, neg_add_eq_sub, sub_ne_zero.mpr hne] at he

-- z に ε 5 を代入すると √5 倍した E が得られる多項式行列 N を定める。
def N (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-z + z^4, z^2 - z^3; z^2 - z^3, z - z^4]

-- 積 N D^k N の計算に現れる係数を多項式 delta として定める。
def delta (z : ℂ) := z - z^2 - z^3 + z^4

-- 1 の原始 5 乗根の 0 乗から 4 乗までの和が 0 になることを示す。
lemma root_sum : 1 + ε 5 + ε 5 ^ 2 + ε 5 ^ 3 + ε 5 ^ 4 = 0 := by
  have hp : IsPrimitiveRoot (ε 5) 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hp.ne_one (by decide)))
  rw [mul_zero]
  calc
    _ = ε 5 ^ 5 - 1 := by ring
    _ = 0 := by rw [hp.pow_eq_one, sub_self]

-- 5 乗根の和の関係式から、delta (ε 5) の 2 乗が 5 になることを示す。
lemma delta_sq : delta (ε 5) ^ 2 = 5 := by
  unfold delta
  linear_combination (ε 5 ^ 4 - 3 * ε 5 ^ 3 + ε 5 ^ 2 + 5 * ε 5 - 5) * root_sum

-- D の n 乗の対角成分を、指数 3n と 2n を 5 で割った余りを使って表す。
lemma D_entries (n : ℕ) :
    (D ^ n).val = !![ε 5 ^ (3*n%5), 0; 0, ε 5 ^ (2*n%5)] := by
  have hp : (ε 5) ^ 5 = 1 := (Complex.isPrimitiveRoot_exp 5 (by decide)).pow_eq_one
  have hd : D.val = diagonal ![ε 5 ^ 3, ε 5 ^ 2] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [D]
  rw [SpecialLinearGroup.coe_pow, hd, diagonal_pow, ← pow_eq_pow_mod (3*n) hp,
    ← pow_eq_pow_mod (2*n) hp, pow_mul, pow_mul]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

-- 二項二面体群 H が生成元 j を含むことを示す。
lemma j_mem : j ∈ H := Subgroup.subset_closure (by simp)
-- j² = −1 を用いて、H が各元の符号を反転しても閉じていることを示す。
lemma neg_mem {x : SL(2, ℂ)} (h : x ∈ H) : -x ∈ H := by
  have hn := H.mul_mem j_mem j_mem
  rw [j_sq] at hn
  simpa using H.mul_mem hn h

-- D = −A 5 と H の符号反転に関する閉性から、D が H に属することを示す。
lemma D_mem : D ∈ H := by
  rw [D_eq]
  exact neg_mem (Subgroup.subset_closure (by simp))

-- 分母を払って 5 乗根の多項式として計算する。
lemma transition (k : Fin 5) (hk : k ≠ 0) :
    ∃ l : Fin 5, ∃ r ∈ H, N (ε 5) * (D ^ k.val).val * N (ε 5) =
      delta (ε 5) • ((D ^ l.val).val * N (ε 5) * r.val) := by
  have hp : (ε 5) ^ 5 = 1 := (Complex.isPrimitiveRoot_exp 5 (by decide)).pow_eq_one
  fin_cases k
  · exact (hk rfl).elim
  case' «1» => refine ⟨4, -(D ^ 4), neg_mem (H.pow_mem D_mem _), ?_⟩
  case' «2» => refine ⟨2, -(D ^ 3 * j), neg_mem (H.mul_mem (H.pow_mem D_mem _) j_mem), ?_⟩
  case' «3» => refine ⟨3, D ^ 2 * j, H.mul_mem (H.pow_mem D_mem _) j_mem, ?_⟩
  case' «4» => refine ⟨1, D ^ 1, H.pow_mem D_mem _, ?_⟩
  all_goals
    simp only [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_mul, D_entries]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [N, delta, j, Matrix.mul_fin_two] <;> ring_nf <;>
      simp only [hp, pow_eq_pow_mod 6 hp, pow_eq_pow_mod 7 hp, pow_eq_pow_mod 8 hp,
        pow_eq_pow_mod 9 hp, pow_eq_pow_mod 10 hp, pow_eq_pow_mod 11 hp,
        pow_eq_pow_mod 12 hp, pow_eq_pow_mod 13 hp, pow_eq_pow_mod 14 hp,
        pow_eq_pow_mod 15 hp] <;> norm_num <;> ring

-- δ² = 5 なので、δ と √5 の符号の違いは H の元 -1 に吸収できる。
lemma E_transition (k : Fin 5) (hk : k ≠ 0) :
    ∃ l : Fin 5, ∃ r ∈ H, E * D ^ k.val * E = D ^ l.val * E * r := by
  obtain ⟨l, r, hr, he⟩ := transition k hk
  have hs : (↑(Real.sqrt 5) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  have hn : (↑(Real.sqrt 5) : ℂ) ≠ 0 := by simp
  have hE : E.val = (↑(Real.sqrt 5) : ℂ)⁻¹ • N (ε 5) := by simp [E, N]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (delta_sq.trans hs.symm) with h | h
  case' inl => refine ⟨l, r, hr, ?_⟩
  case' inr => refine ⟨l, -r, neg_mem hr, ?_⟩
  all_goals
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg, hE,
      Matrix.smul_mul, Matrix.mul_smul, he, h]
    simp only [neg_smul, smul_neg, mul_neg, smul_smul, mul_assoc, inv_mul_cancel₀ hn, mul_one]

-- 左剰余類 D^k E H の元を表すため、k と x に対して積 D^k E x を定める。
def rep (k : Fin 5) (x : SL(2, ℂ)) := D ^ k.val * E * x

-- E が H に属さないことから、各左剰余類 D^k E H が H と交わらないことを示す。
lemma rep_outside (k : Fin 5) {x : SL(2, ℂ)} (hx : x ∈ H) : rep k x ∉ H := by
  intro h
  have he := H.mul_mem (H.inv_mem (H.pow_mem D_mem k.val)) (H.mul_mem h (H.inv_mem hx))
  exact E_outside (by simpa only [rep, mul_inv_cancel_right, inv_mul_cancel_left] using he)

-- 指数 k と H の元 x の組を D^k E x に送り、五つの左剰余類の元を列挙する。
def orbitMap (p : Fin 5 × ↥H) := rep p.1 p.2.val

-- 異なる剰余類が交われば、0 < m < 5 に対して E D^m E が H に入る。
-- E_transition で書き直すと E ∈ H となり矛盾する。
lemma orbit_injective : Function.Injective orbitMap := by
  rintro ⟨k, x⟩ ⟨l, y⟩ he
  change D ^ k.val * E * x.val = D ^ l.val * E * y.val at he
  by_cases hkl : k = l
  · subst l
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  let m : Fin 5 := ⟨(5 + l.val - k.val) % 5, by omega⟩
  have hm : m ≠ 0 := by
    intro h
    have hz : (5 + l.val - k.val) % 5 = 0 := congrArg Fin.val h
    exact hkl (Fin.ext (by omega))
  have hd : D ^ l.val = D ^ k.val * D ^ m.val := by
    change D ^ l.val = D ^ k.val * D ^ ((5 + l.val - k.val) % 5)
    rw [← pow_eq_pow_mod _ D_five, ← pow_add,
      show k.val + (5 + l.val - k.val) = 5 + l.val by omega, pow_add, D_five, one_mul]
  rw [hd, mul_assoc (D ^ k.val), mul_assoc (D ^ k.val), mul_assoc (D ^ k.val)] at he
  have he' := congrArg (E * ·) (mul_left_cancel he)
  obtain ⟨n, r, hr, h⟩ := E_transition m hm
  simp only [← mul_assoc, E_sq, h] at he'
  exfalso
  apply (rep_outside n (H.mul_mem hr y.property))
  unfold rep
  rw [← mul_assoc, ← he']
  exact H.mul_mem (neg_mem H.one_mem) x.property

-- j D^n を D^(5−n) j に書き直し、j の左乗法による剰余類の移り先を求める。
lemma jD (n : ℕ) (hn : n < 5) : j * D ^ n = D ^ (5 - n) * j := by
  have h : SemiconjBy j D D⁻¹ := by
    change j * D = D⁻¹ * j
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [D, j]
  have hi : (D⁻¹)^n = D ^ (5 - n) := by
    rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_add, Nat.add_sub_of_le hn.le, D_five]
  rw [(h.pow_right n).eq, hi]

-- H の生成元 A 5 と j が二項二十面体群に属することから、H がその部分群であることを示す。
lemma H_le : H ≤ BI120_subgroup := by
  have hj : j ∈ BI120_subgroup := Subgroup.subset_closure (by simp)
  have hd : D ∈ BI120_subgroup := Subgroup.subset_closure (by simp)
  have hn := BI120_subgroup.mul_mem hj hj
  rw [j_sq] at hn
  apply (Subgroup.closure_le _).mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · have h := BI120_subgroup.mul_mem hn hd
    simpa only [neg_one_mul, D_eq, neg_neg, SetLike.mem_coe] using h
  · exact hj

-- 二項二面体群の位数公式に n = 5 を代入し、H の位数が 20 であることを示す。
lemma H_card : Nat.card ↥H = 20 := binary_dihedral_order 5 (by decide)

-- H と五つの左剰余類 D^k E H の和集合を forms と定める。
def forms : Set SL(2, ℂ) := (H : Set SL(2, ℂ)) ∪ Set.range orbitMap

-- D⁵ = 1 を用いて、任意の自然数 n と x ∈ H に対し D^n E x が forms に属することを示す。
lemma form_mem (n : ℕ) {x : SL(2, ℂ)} (hx : x ∈ H) :
    D ^ n * E * x ∈ forms := by
  exact Or.inr ⟨(⟨n % 5, by omega⟩, ⟨x, hx⟩), by
    change D ^ (n % 5) * E * x = _
    rw [← pow_eq_pow_mod _ D_five]⟩

-- 各生成元 j, D, E を左から掛けても forms の元が再び forms に属することを示す。
lemma forms_stable (g : SL(2, ℂ)) (hg : g ∈ ({j, D, E} : Set SL(2, ℂ))) :
    Set.MapsTo (g * ·) forms forms := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hx with hx | ⟨⟨k, a⟩, rfl⟩
  · rcases hg with rfl | rfl | rfl
    · exact Or.inl (H.mul_mem j_mem hx)
    · exact Or.inl (H.mul_mem D_mem hx)
    · simpa using form_mem 0 hx
  change g * (D ^ k.val * E * a.val) ∈ forms
  rcases hg with rfl | rfl | rfl
  · rw [← mul_assoc, ← mul_assoc, jD _ k.isLt, mul_assoc _ j E, jE,
      mul_neg, ← mul_assoc, neg_mul, mul_assoc, ← mul_neg]
    exact form_mem _ (neg_mem (H.mul_mem j_mem a.property))
  · rw [← mul_assoc, ← mul_assoc, ← pow_succ']
    exact form_mem _ a.property
  · by_cases hk : k = 0
    · subst k
      simp only [Fin.val_zero, pow_zero, one_mul, ← mul_assoc, E_sq]
      exact Or.inl (H.mul_mem (neg_mem H.one_mem) a.property)
    obtain ⟨l, r, hr, he⟩ := E_transition k hk
    rw [← mul_assoc, ← mul_assoc, he, mul_assoc]
    exact form_mem _ (H.mul_mem hr a.property)

/-- H と D^k E H (0 ≤ k < 5) が生成群全体を尽くす。 -/
lemma forms_eq (hf : forms.Finite) : BI120 = forms := by
  apply Set.Subset.antisymm
  · exact closure_subset_of_stable hf (Or.inl H.one_mem) forms_stable
  · rintro x (hx | ⟨⟨k, a⟩, rfl⟩)
    · exact H_le hx
    · have hE : E ∈ BI120_subgroup := Subgroup.subset_closure (by simp)
      exact BI120_subgroup.mul_mem
        (BI120_subgroup.mul_mem (BI120_subgroup.pow_mem (H_le D_mem) k.val) hE)
        (H_le a.property)

/-- 位数 20 の二項二面体群の相異なる 6 個の左剰余類を数える。 -/
theorem binary_icosahedral_order : Nat.card BI120 = 120 := by
  have hf : (H : Set SL(2, ℂ)).Finite :=
    Set.finite_of_ncard_pos (show 0 < Nat.card ↥H by rw [H_card]; decide)
  let : Finite ↥H := hf
  have hr := Set.finite_range orbitMap
  have hd : Disjoint (H : Set SL(2, ℂ)) (Set.range orbitMap) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨⟨k, a⟩, rfl⟩
    exact rep_outside k a.property hx
  have hc : (H : Set SL(2, ℂ)).ncard = 20 := H_card
  rw [Nat.card_coe_set_eq, forms_eq (hf.union hr), forms, Set.ncard_union_eq hd hf hr,
    Set.ncard_range_of_injective orbit_injective, Nat.card_prod, Nat.card_fin, H_card, hc]

end
