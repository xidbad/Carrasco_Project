import SL2.Section2_1.Involutions
import SL2.Section2_1.Unitarization

/-! # §2.2 Step 1　ユニタリ化と二重被覆による部分群の対応 -/

open Matrix MatrixGroups Quaternion MulAction

noncomputable section

-- 恒等回転の逆像が ±I₂ であることを元の等式で表す。
theorem kernel_iff (g : SU 2) : su2ToSO3 g = 1 ↔ g = 1 ∨ g = minusI := by
  rw [← MonoidHom.mem_ker, su2ToSO3_ker, mem_plusminusI]

/-- 命題10による共役を単射準同型として取り出す。 -/
theorem unitarize (G : Subgroup SL(2, ℂ)) [Finite G] :
    ∃ (Q : SL(2, ℂ)) (f : G →* SU 2), Function.Injective f ∧
      ∀ g : G, (f g).val = (Q * g.val * Q⁻¹).val := by
  obtain ⟨Q,hQ⟩ := prop10 G
  let e := MulAut.conj Q
  let f : G →* SU 2 := {
    toFun := fun g => ⟨(e g.val).val, hQ g g.property⟩
    map_one' := by apply Subtype.ext; change (e 1).val = _; rw [map_one]; rfl
    map_mul' := fun a b => by
      apply Subtype.ext
      change (e (a.val * b.val)).val = _
      rw [map_mul]; rfl }
  exact ⟨Q,f,fun _ _ h => Subtype.ext (e.injective (Subtype.ext (congrArg (fun a : SU 2 => a.val) h))),
    fun _ => rfl⟩

/-- 全逆像。 -/
abbrev liftGroup (K : Subgroup (SO 3)) := K.comap su2ToSO3

-- 回転群の全逆像を再び射影すると元の回転群になる。
theorem image_lift (K : Subgroup (SO 3)) : (liftGroup K).Gbar = K :=
  Subgroup.map_comap_eq_self_of_surjective su2ToSO3_surjective K

-- 任意の回転部分群の全逆像は −I₂ を含む。
theorem minus_mem (K : Subgroup (SO 3)) : minusI ∈ liftGroup K := by
  change su2ToSO3 minusI ∈ K
  rw [(kernel_iff _).mpr (.inr rfl)]
  exact K.one_mem

-- −I₂ を含む部分群はその像の全逆像に等しい。
theorem lift_image (H : Subgroup (SU 2)) (h : minusI ∈ H) :
    liftGroup H.Gbar = H :=
  Subgroup.comap_map_eq_self (by rw [su2ToSO3_ker]; simpa [plusminusI] using h)

-- 有限回転群の全逆像が有限であることを示す。
instance finiteLift (K : Subgroup (SO 3)) [Finite K] : Finite (liftGroup K) := by
  let f := su2ToSO3.subgroupMap (liftGroup K)
  have : Finite ((liftGroup K).map su2ToSO3) := by change Finite (liftGroup K).Gbar; rw [image_lift]; infer_instance
  refine f.finite_iff_finite_ker_range.mpr ⟨?_, inferInstance⟩
  have h : Set.Finite (↑su2ToSO3.ker : Set (SU 2)) := by
    rw [su2ToSO3_ker]
    exact ((Set.finite_singleton minusI).insert 1).subset
      (fun x hx => (mem_plusminusI x).mp hx)
  have : Finite su2ToSO3.ker := h.to_subtype
  exact Finite.of_injective (fun x : f.ker => (⟨x.val.val, congrArg Subtype.val (show f x.val = 1 from x.property)⟩ : su2ToSO3.ker))
    (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun a : su2ToSO3.ker => a.val) he)))

-- 二重被覆による全逆像の位数は回転群の位数の2倍である。
theorem card_lift (K : Subgroup (SO 3)) [Finite K] :
    Nat.card (liftGroup K) = 2 * Nat.card K := by
  rw [(consequently _).1 (minus_mem K), image_lift]

/-- 偶数位数の場合は全逆像、残りは奇数位数の巡回群。 -/
theorem reduction (H : Subgroup (SU 2)) [Finite H] :
    (H = liftGroup H.Gbar ∧ Nat.card H = 2 * Nat.card H.Gbar) ∨
    (Odd (Nat.card H) ∧ IsCyclic H ∧ Nonempty (H ≃* H.Gbar)) := by
  by_cases h : minusI ∈ H
  · exact .inl ⟨(lift_image H h).symm, (consequently H).1 h⟩
  obtain ⟨_,ho,hc⟩ := (consequently H).2 h
  unfold Subgroup.Gbar
  refine .inr ⟨ho,hc,⟨MulEquiv.ofBijective (su2ToSO3.subgroupMap H)
    ⟨?_, su2ToSO3.subgroupMap_surjective H⟩⟩⟩
  rw [← MonoidHom.ker_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro x hx
  rcases (kernel_iff x.val).mp (congrArg Subtype.val (show su2ToSO3.subgroupMap H x = 1 from hx)) with he | he
  · exact Subgroup.mem_bot.mpr (Subtype.ext he)
  · exact (h (he ▸ x.property)).elim

end
