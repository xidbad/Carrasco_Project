import SL3.Section3_5.ValentinerFrame

/-! E を保つ基底変換と V の左乗による二つの座標の符号と順序の正規化。 -/
open Matrix Subgroup
noncomputable section
namespace SL3Val

def B := sl3S*sl3T*sl3P

set_option maxHeartbeats 1500000

theorem matrixB : B.val = M (-sl3Den) sl3Den 1 := by
  unfold B
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,sl3P_matrix,mul_smul_comm,
    inv_smul_eq_iff₀ sl3Den_ne]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl3S,sl3T,M,om] <;> ring_nf <;>
    simp [sl3Den_sq,show sl3Den^3 = -3*sl3Den by rw [pow_succ,sl3Den_sq],
      show sl3Den^4 = 9 by rw [show 4=2*2 by decide,pow_mul,sl3Den_sq]; norm_num] <;> ring

theorem reflect {a b h : ℂ} {x : SL3C} (e : x.val = M a b h) :
    (B*x*B⁻¹).val = M (-b) (-a) h := by
  have m : B.val * M a b h = M (-b) (-a) h * B.val := by
    rw [matrixB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M] <;> ring_nf <;>
      simp [sl3Den_sq,show sl3Den^3 = -3*sl3Den by rw [pow_succ,sl3Den_sq]] <;> ring
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,e,m,Matrix.mul_assoc,
    ← SpecialLinearGroup.coe_mul,mul_inv_cancel,SpecialLinearGroup.coe_one,Matrix.mul_one]

def Reach (G : Subgroup SL3C) (a b h : ℂ) : Prop :=
  ∃ P, sl3E ≤ sl3Conjugate G P ∧ ∃ x ∈ sl3Conjugate G P, x ∉ sl3E ∧ x.val = M a b h

variable {G : Subgroup SL3C} {a b h : ℂ}

theorem Reach.rot (r : Reach G a b h) : Reach G b (-a) h := by
  obtain ⟨P,le,x,hx,n,e⟩ := r
  exact ⟨P,le,_,(sl3Conjugate G P).mul_mem (le sl3V_mem) hx,
    fun t => n ((sl3E.mul_mem_cancel_left sl3V_mem).mp t),rotate e⟩

theorem Reach.ref (r : Reach G a b h) : Reach G (-b) (-a) h := by
  obtain ⟨P,le,x,hx,n,e⟩ := r
  have nb := sl3E_normal_F (sl3F.mul_mem
    (sl3F.mul_mem (sl3CF sl3S_mem) (sl3CF sl3T_mem)) sl3P_mem)
  change B ∈ normalizer (sl3E : Set SL3C) at nb
  refine ⟨B*P,?_⟩
  rw [← sl3Conjugate_mul]
  refine ⟨?_,B*x*B⁻¹,⟨x,hx,rfl⟩,fun m => n ((mem_normalizer_iff.mp nb x).mpr m),reflect e⟩
  intro y hy
  exact ⟨B⁻¹*y*(B⁻¹)⁻¹,le ((mem_normalizer_iff.mp (inv_mem nb) y).mp hy),by
    change B*(B⁻¹*y*(B⁻¹)⁻¹)*B⁻¹ = y
    group⟩

theorem Reach.neg (r : Reach G a b h) : Reach G (-a) b h := by
  simpa using r.ref.rot

theorem Reach.swap (r : Reach G a b h) : Reach G b a h := by
  simpa using r.neg.rot

theorem Reach.signs (r : Reach G a b h) {u v : ℂ} (e : a^2 = u^2) (d : b^2 = v^2) :
    Reach G u v h := by
  have changeFirst {i j k : ℂ} (t : Reach G i j h) (eq : i^2 = k^2) : Reach G k j h := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with eq|eq
    · rwa [← eq]
    simpa [eq] using t.neg
  exact (changeFirst (changeFirst r e).swap d).swap

theorem noF [Finite G] [IsSimpleGroup (G ⧸ sl3Scalars G)]
    (card : Nat.card G = 1080) (size : Nat.card (G ⧸ sl3Scalars G) = 360)
    (P : SL3C) : ¬ sl3F ≤ sl3Conjugate G P := by
  intro le
  let H := sl3Conjugate sl3F P⁻¹
  have sub : H ≤ G := by
    have t : H ≤ sl3Conjugate (sl3Conjugate G P) P⁻¹ := map_mono le
    rwa [sl3Conjugate_cancel] at t
  have ch : Nat.card H = 216 := (card_map_of_injective (MulAut.conj P⁻¹).injective).trans sl3F_card
  let K := H.subgroupOf G
  let q := QuotientGroup.mk' (sl3Scalars G)
  have i := K.index_mul_card
  rw [card,show Nat.card K = 216 from (Nat.card_congr (subgroupOfEquivOfLe sub).toEquiv).trans ch] at i
  have idx : K.index = 5 := by omega
  have sm : K.map q ≠ ⊤ := by
    intro e
    have d := K.card_map_dvd q
    rw [e,card_top,size,show Nat.card K = 216 from
      (Nat.card_congr (subgroupOfEquivOfLe sub).toEquiv).trans ch] at d
    contradiction
  have m := sl3IndexBound _ sm
  have j := Nat.le_of_dvd (show 0 < K.index by omega)
    (K.index_map_dvd (QuotientGroup.mk'_surjective (sl3Scalars G)))
  rw [size] at m
  exact (by decide : ¬ 360 ≤ Nat.factorial 5) (m.trans (Nat.factorial_le (j.trans idx.le)))

theorem canonical [Finite G] [IsSimpleGroup (G ⧸ sl3Scalars G)]
    (card : Nat.card G = 1080) (size : Nat.card (G ⧸ sl3Scalars G) = 360)
    {P : SL3C} (le : sl3E ≤ sl3Conjugate G P)
    {x : SL3C} (hx : x ∈ sl3Conjugate G P) (ne : x ∉ sl3E)
    (c : Commute x sl3MinusSwap) (n : x*sl3V = sl3MinusSwap*sl3V*x)
    (s : x^2 = 1 ∨ x^2 = sl3MinusSwap) : Reach G 1 (Real.sqrt 5) (-1) := by
  obtain ⟨a,b,⟨e,u⟩|⟨e,u,v⟩⟩ := shapes
    ((card_map_of_injective (MulAut.conj P).injective).trans card) le hx c n s
  · have r : Reach G a b (-1) := ⟨P,le,x,hx,ne,e⟩
    rcases u with ⟨i,j⟩|⟨i,j⟩
    · exact r.signs (by rw [i,one_pow]) (j.trans sl3Five_sq.symm)
    exact r.swap.signs (by rw [j,one_pow]) (i.trans sl3Five_sq.symm)
  have r : Reach G a b 1 := ⟨P,le,x,hx,ne,e⟩
  obtain ⟨Q,l,y,m,_,f⟩ := r.signs (u.trans (by rw [neg_sq,sl3Den_sq] : -3 = (-sl3Den)^2))
    (v.trans sl3Den_sq.symm)
  have eq : y = B := Subtype.ext (f.trans matrixB.symm)
  rw [eq] at m
  have st := l (sl3E.mul_mem (sl3CE sl3S_mem) (sl3CE sl3T_mem))
  have mp : sl3P ∈ sl3Conjugate G Q := ((sl3Conjugate G Q).mul_mem_cancel_left st).mp m
  exfalso
  apply noF card size Q
  apply (Subgroup.closure_le _).mpr
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨l (sl3CE sl3S_mem),l (sl3CE sl3T_mem),l sl3V_mem,mp⟩

end SL3Val
end
