import SL2.Theorem3.AxisGenerators
import SL2.Section2_4.BinaryDihedral
import SL2.Section2_6.BinaryOctahedral
import SL2.Section2_7.BinaryIcosahedral

/-! # 定理3　SL(2, ℂ) の有限部分群の共役分類

極の軌道ごとに選んだ二元を標準生成元へ同時に移す。得られた包含は
二重被覆の位数公式と各標準群の位数から等号になる。 -/
open MatrixGroups MulAction
noncomputable section

namespace Binary

-- 同時共役で標準生成元が像に入り、位数も一致すれば共役像は標準群全体に等しい。
lemma identify (P L : Subgroup (SU 2)) [Finite P] (hc : Nat.card P = Nat.card L)
    {x y u v : SU 2} (hx : x ∈ P) (hy : y ∈ P) (hl : L = Subgroup.closure {u,v})
    (a : tr x = tr u) (b : tr y = 0) (d : tr v = 0)
    (f : tr (x*y) = tr (u*v)) (r : tr u ^ 2 + tr (u*v) ^ 2 ≠ 4) :
    ∃ c : SU 2, P.map (MulAut.conj c).toMonoidHom = L := by
  obtain ⟨c,hu,hv⟩ := pair a b d f r
  let F := (MulAut.conj c).toMonoidHom
  have : Finite (P.map F) := Finite.of_surjective _ (F.subgroupMap_surjective P)
  have h : L ≤ P.map F := by
    rw [hl,Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨⟨x,hx,hu⟩,⟨y,hy,hv⟩⟩
  exact ⟨c,(Subgroup.eq_of_le_of_card_ge h
    ((Subgroup.card_map_of_injective (show Function.Injective F from
      (MulAut.conj c).injective)).trans hc).le).symm⟩

variable (K : Subgroup (SO 3)) [Finite K]

-- 二面体型の回転群の全逆像を標準の二項二面体群に共役で移す。
lemma dihedral (e : Fin 3 ≃ Orbits K) (ha : indexOfAxis K (e 0) = 2)
    (hb : indexOfAxis K (e 1) = 2) (hc : 2 ≤ indexOfAxis K (e 2))
    (hn : Nat.card K = 2 * indexOfAxis K (e 2)) :
    ∃ c : SU 2, (liftGroup K).map (MulAut.conj c).toMonoidHom =
      BD4n_binary (indexOfAxis K (e 2)) := by
  let n := indexOfAxis K (e 2)
  have h : 2 ≤ n := hc
  have hs := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n)
    ((orbit_data K (e 2)).2.2.trans hn)
  obtain ⟨x,hx,y,hy,a,b,f⟩ := dihedralPair K e ha hb hs
  have hr : BD4n_R n = gen (2*n) := by
    apply Subtype.ext
    change Matrix.diagonal ![ε (2*n), (ε (2*n))⁻¹] = _
    rw [coe_diagHom,coe_epsC]
    ext i j; fin_cases i <;> fin_cases j <;> simp [epsilon]
  have hj : BD4n_S = J := rfl
  have hz : tr (BD4n_R n * BD4n_S) = 0 := by
    rw [hr,hj,tr,qm,show q J = _ from J_quat]
    change 2 * (quatOf (epsC (2*n)) * _).re = 0
    simp [quatOf]
  have he : Nat.card (liftGroup K) = Nat.card (BD4n_binary n) := by
    rw [card_lift,hn,BD4n_cardinality n (by omega)]
    unfold n; omega
  refine identify _ _ he hx hy (show BD4n_binary n = Subgroup.closure {BD4n_R n,BD4n_S} from rfl)
    (by rw [hr,gen_tr]; exact a) b (by rw [hj,tr,show q J = _ from J_quat]; simp)
    (f.trans hz.symm) ?_
  rw [hz,hr,zero_pow (by decide : 2 ≠ 0),add_zero]
  apply nonscalar
  intro t
  have ho : gen (2*n)^2 = 1 := by
    rcases (kernel_iff _).mp t with g|g
    · rw [g,one_pow]
    · rw [g,sq,minusI_mul_minusI]
  have hd := orderOf_dvd_of_pow_eq_one ho
  rw [orderOf_gen (by omega)] at hd
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega) hd

-- 四面体型の回転群の全逆像を標準の二項四面体群に共役で移す。
lemma tetrahedral (e : Fin 3 ≃ Orbits K) (ha : indexOfAxis K (e 0) = 2)
    (hb : indexOfAxis K (e 1) = 3) (hc : indexOfAxis K (e 2) = 3)
    (hn : Nat.card K = 12) :
    ∃ c : SU 2, (liftGroup K).map (MulAut.conj c).toMonoidHom = BT24_binary := by
  obtain ⟨x,hx,y,hy,a,b,f⟩ := solidPair K e ha hb hc (.inl rfl) (by omega)
  have t := skein y x
  rw [cycle y,cycle y⁻¹,b,f] at t
  have hy' : tr (x*y⁻¹) = -1 := by linarith
  have u : tr Bu = 1 := by rw [tr,show q Bu = _ from quaternion_B]; norm_num
  have v : tr Iu = 0 := by rw [tr,show q Iu = _ from quaternion_i]; norm_num
  have w : tr (Bu*Iu) = -1 := by
    rw [tr,qm,show q Bu = _ from quaternion_B,show q Iu = _ from quaternion_i]
    norm_num
  exact identify _ _ (by rw [card_lift,hn,BT24_cardinality]) hx
    ((liftGroup K).inv_mem hy) BT24_two_generators (by rw [a,a3,u])
    ((invTr y).trans b) v (hy'.trans w.symm) (by rw [u,w]; norm_num)

-- 八面体型の回転群の全逆像を標準の二項八面体群に共役で移す。
lemma octahedral (e : Fin 3 ≃ Orbits K) (ha : indexOfAxis K (e 0) = 2)
    (hb : indexOfAxis K (e 1) = 3) (hc : indexOfAxis K (e 2) = 4)
    (hn : Nat.card K = 24) :
    ∃ c : SU 2, (liftGroup K).map (MulAut.conj c).toMonoidHom = BO48_binary := by
  obtain ⟨x,hx,y,hy,a,b,f⟩ := solidPair K e ha hb hc (.inr (.inl rfl)) (by omega)
  have u : tr Cu⁻¹ = √2 := by
    rw [invTr,tr,show q Cu = _ from quaternion_C]
    change 2 * (1 / √2) = √2
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have v : tr (Cu*Bu) = 0 := by
    rw [tr,qm,show q Cu = _ from quaternion_C,show q Bu = _ from quaternion_B]
    simp
  have w : tr (Cu⁻¹*(Cu*Bu)) = 1 := by
    rw [inv_mul_cancel_left,tr,show q Bu = _ from quaternion_B]; norm_num
  exact identify _ _ (by rw [card_lift,hn,BO48_cardinality]) hx hy
    BO48_two_generators (by rw [a,a4,u]) b v (f.trans w.symm)
    (by rw [u,w,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num)

-- 二十面体型の回転群の全逆像を標準の二項二十面体群に共役で移す。
lemma icosahedral (e : Fin 3 ≃ Orbits K) (ha : indexOfAxis K (e 0) = 2)
    (hb : indexOfAxis K (e 1) = 3) (hc : indexOfAxis K (e 2) = 5)
    (hn : Nat.card K = 60) :
    ∃ c : SU 2, (liftGroup K).map (MulAut.conj c).toMonoidHom = BI120_binary := by
  obtain ⟨x,hx,y,hy,a,b,f⟩ := solidPair K e ha hb hc (.inr (.inr rfl)) (by omega)
  obtain ⟨d,s,t,hd,he,_,_,hs⟩ := BI120_axis_parameters
  have u : tr Du = -BI120_φ := by unfold tr q; rw [hd]; dsimp; ring
  have v : tr Eu = 0 := by unfold tr q; rw [he]; simp
  have w : tr (Du*Eu) = -1 := by
    rw [tr,qm]; unfold q; rw [hd,he]; simp; linarith
  exact identify _ _ (by rw [card_lift,hn,BI120_cardinality])
    ((liftGroup K).mul_mem (minus_mem K) hx) hy BI120_two_generators
    (by rw [negTr,a,a5,u]) b v (by rw [mul_assoc,negTr,f,w])
    (by rw [u,w,neg_sq,gold_sq]; linarith [goldBounds.2])

/-- ユニタリ化と SU(2) 内の共役を合成する。 -/
lemma compose (G : Subgroup SL(2, ℂ)) (Q : SL(2, ℂ)) (P : Subgroup (SU 2))
    (e : G ≃* P) (he : ∀ g : G, (e g).val.val = (Q * g.val * Q⁻¹).val)
    (c : SU 2) :
    G.map (MulAut.conj (su2ToSL c * Q)).toMonoidHom =
      (P.map (MulAut.conj c).toMonoidHom).map su2ToSL := by
  have h (g : G) : MulAut.conj (su2ToSL c * Q) g.val =
      su2ToSL (MulAut.conj c (e g).val) := by
    have eq : su2ToSL (e g).val = Q * g.val * Q⁻¹ := Subtype.ext (he g)
    rw [map_mul,MulAut.mul_apply]
    change su2ToSL c * (Q * g.val * Q⁻¹) * _ = su2ToSL (c * (e g).val * c⁻¹)
    rw [map_mul,map_mul,map_inv,eq]
  ext z
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨_,⟨_,(e ⟨g,hg⟩).property,rfl⟩,(h ⟨g,hg⟩).symm⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨g,hg⟩ := e.surjective ⟨y,hy⟩
    exact ⟨_,g.property,(h g).trans (by rw [hg]; rfl)⟩

end Binary

/-- Carrasco, 定理3（p. 8）。任意の有限部分群は SL(2, ℂ) 内の共役により、
巡回群、二項二面体群、二項四面体群、二項八面体群、二項二十面体群の
いずれかの標準行列群に移る。 -/
theorem theorem_3 (G : Subgroup SL(2, ℂ)) [Finite G] :
    ∃ Q : SL(2, ℂ), let L := G.map (MulAut.conj Q).toMonoidHom
      (∃ n : ℕ, 1 ≤ n ∧ L = cyclicSubgroup n) ∨
      (∃ n : ℕ, 2 ≤ n ∧ L = BD4n_subgroup n) ∨
      L = BT24_subgroup ∨ L = BO48_subgroup ∨ L = BI120_subgroup := by
  obtain ⟨Q,P,e,he,hf,h⟩ := construction G
  have eq := Binary.compose G Q P e he
  rcases h with h|⟨hl,_,f,ha,hb⟩
  · have : Finite P := Finite.of_surjective _ e.surjective
    have : IsCyclic P := isCyclic_of_surjective _ e.surjective
    obtain ⟨c,hc⟩ := Binary.cyclic P
    refine ⟨su2ToSL c * Q,.inl ⟨Nat.card P,Nat.card_pos,?_⟩⟩
    rw [eq,hc,map_Cn_eq_cyclicSubgroup]
  have transport (c : SU 2) :
      G.map (MulAut.conj (su2ToSL c * Q)).toMonoidHom =
        ((liftGroup P.Gbar).map (MulAut.conj c).toMonoidHom).map su2ToSL :=
    (eq c).trans (congrArg (fun T : Subgroup (SU 2) =>
      (T.map (MulAut.conj c).toMonoidHom).map su2ToSL) hl)
  rcases hb with ⟨hb,hc,hn⟩|⟨hb,⟨hc,hn⟩|⟨hc,hn⟩|⟨hc,hn⟩⟩
  · obtain ⟨c,hc'⟩ := Binary.dihedral _ f ha hb hc hn
    refine ⟨su2ToSL c * Q,.inr (.inl ⟨_,hc,?_⟩)⟩
    rw [transport,hc',BD4n_matrices]
  · obtain ⟨c,hc'⟩ := Binary.tetrahedral _ f ha hb hc hn
    refine ⟨su2ToSL c * Q,.inr (.inr (.inl ?_))⟩
    rw [transport,hc',BT24_matrices]
  · obtain ⟨c,hc'⟩ := Binary.octahedral _ f ha hb hc hn
    refine ⟨su2ToSL c * Q,.inr (.inr (.inr (.inl ?_)))⟩
    rw [transport,hc',BO48_matrices]
  · obtain ⟨c,hc'⟩ := Binary.icosahedral _ f ha hb hc hn
    refine ⟨su2ToSL c * Q,.inr (.inr (.inr (.inr ?_)))⟩
    rw [transport,hc',BI120_matrices]

/-- 定理3の系。共役写像を G に制限すると、5系列のいずれかへの群同型を得る。 -/
theorem theorem_3_iso (G : Subgroup SL(2, ℂ)) [Finite G] :
    (∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃* cyclicSubgroup n)) ∨
    (∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃* BD4n_subgroup n)) ∨
    Nonempty (G ≃* BT24_subgroup) ∨
    Nonempty (G ≃* BO48_subgroup) ∨
    Nonempty (G ≃* BI120_subgroup) := by
  obtain ⟨Q, h⟩ := theorem_3 G
  have iso {L : Subgroup SL(2, ℂ)} (hL : G.map (MulAut.conj Q).toMonoidHom = L) :
      Nonempty (G ≃* L) := by
    subst L
    exact ⟨G.equivMapOfInjective (MulAut.conj Q).toMonoidHom (MulAut.conj Q).injective⟩
  rcases h with ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | h | h | h
  · exact .inl ⟨n, hn, iso h⟩
  · exact .inr (.inl ⟨n, hn, iso h⟩)
  · exact .inr (.inr (.inl (iso h)))
  · exact .inr (.inr (.inr (.inl (iso h))))
  · exact .inr (.inr (.inr (.inr (iso h))))

end
