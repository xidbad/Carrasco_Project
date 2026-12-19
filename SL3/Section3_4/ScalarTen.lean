import SL3.Section3_4.RepeatedPair
import SL3.Section3_4.FourthRoots

/-! 非可換な位数5の二元をもつブロック群から位数10のスカラー行列を取り出す。 -/
open Matrix MatrixGroups Subgroup
noncomputable section
local instance sl3ScalarFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

-- 行列式を補正した像の各元は、行列式が1の元からも持ち上がる。
theorem sl3DropSurj {H : Subgroup SL3BlockGL}
    (e : (sl3DropDet H (p:=5) (.inl rfl)).range ≃* BI120_subgroup)
    (X : sl3DetPart H 5) :
    sl3Lift2 (sl3DropDet H (.inl (rfl : 5 = 5)) X) ∈ H := by
  let f := sl3DropDet H (p:=5) (.inl rfl)
  let F := e.toMonoidHom.comp f.rangeRestrict
  let D := sl3DetPart H 5
  let d := GeneralLinearGroup.det.comp D.subtype
  have t : d.ker.map F = ⊤ := by
    apply sl3BinaryFifths
    intro y
    obtain ⟨x,rfl⟩ := (e.surjective.comp f.rangeRestrict_surjective) y
    exact ⟨x^5,MonoidHom.mem_ker.mpr (by rw [map_pow]; exact x.property.2),map_pow F x 5⟩
  obtain ⟨x,hx,eq⟩ := (show F X ∈ d.ker.map F by rw [t]; trivial)
  have u : f x = f X := congrArg Subtype.val (e.injective eq)
  change sl3Lift2 (f X) ∈ H
  rw [← u]
  have det : x.val.val.det = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hx)
  have v : sl3Lift2 (f x) = x.val := by
    apply Units.ext
    change x.val.val.det^(5/2) • x.val.val = x.val.val
    rw [det,one_pow,one_smul]
  rw [v]
  exact x.property.1

-- 行列式が非自明な場合、補正因子と中心の対合を掛けて位数10を得る。
set_option maxHeartbeats 900000 in
theorem sl3BlockTen (H : Subgroup SL3BlockGL) [Finite H]
    {x y : SL3BlockGL} (a : x ∈ H) (b : y ∈ H) (hx : x^5 = 1) (hy : y^5 = 1)
    (ne : x*y ≠ y*x) (nx : x.val.det ≠ 1) :
    ∃ w ∈ H, orderOf w = 10 ∧ ∃ c : ℂ, w.val = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let p : ℕ := 5
  have hp : p = 5 ∨ p = 7 := .inl rfl
  let D := sl3DetPart H p
  have le : D ≤ H := inf_le_left
  have : Finite D := Finite.of_injective _ (Subgroup.inclusion_injective le)
  have mem (g : SL3BlockGL) (m : g ∈ H) (u : g^p = 1) : g ∈ D := by
    refine ⟨m,?_⟩
    change GeneralLinearGroup.det g ^ p = 1
    rw [← map_pow,u,map_one]
  let X : D := ⟨x,mem _ a hx⟩
  let Y : D := ⟨y,mem _ b hy⟩
  let f := sl3DropDet H hp
  let F := f.rangeRestrict
  have : Finite f.range := Finite.of_surjective F f.rangeRestrict_surjective
  have nc : F X * F Y ≠ F Y * F X := by
    intro e
    apply ne
    apply Units.ext
    have t := congrArg (fun k : f.range => k.val.val) e
    change (x.val.det^(p/2) • x.val) * (y.val.det^(p/2) • y.val) =
      (y.val.det^(p/2) • y.val) * (x.val.det^(p/2) • x.val) at t
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,
      mul_comm (y.val.det^(p/2))] at t
    have nz := mul_ne_zero (pow_ne_zero (p/2) (GeneralLinearGroup.det_ne_zero x))
      (pow_ne_zero (p/2) (GeneralLinearGroup.det_ne_zero y))
    exact (smul_right_injective _ nz) t
  obtain ⟨five,⟨iso⟩,w,ow⟩ := sl3PairSL2 f.range hp (F X) (F Y)
    (by rw [← map_pow,show X^p = 1 from Subtype.ext hx,map_one])
    (by rw [← map_pow,show Y^p = 1 from Subtype.ext hy,map_one]) nc
  let z := sl3Lift2 (f X) * x⁻¹
  have mz : z ∈ H := H.mul_mem (sl3DropSurj iso X) (H.inv_mem a)
  have vz : z.val = x.val.det^2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    unfold z
    rw [Units.val_mul]
    change (x.val.det^(p/2) • x.val) * (x⁻¹).val = _
    rw [show p/2 = 2 by unfold p; decide]
    rw [Matrix.smul_mul,show x.val * (x⁻¹).val = 1 from congrArg Units.val (mul_inv_cancel x)]
  have oz : orderOf z = 5 := by
    apply orderOf_eq_prime
    · apply Units.ext
      change z.val ^ 5 = 1
      rw [vz,smul_pow,one_pow,← pow_mul,mul_comm,pow_mul,
        show x.val.det^5 = 1 from sl3DetPower X,one_pow,one_smul]
    intro eq
    have u := congrFun (congrFun vz 0) 0
    rw [eq] at u
    have h : x.val.det^2 = 1 := by simpa using u.symm
    have t : x.val.det^5 = 1 := sl3DetPower X
    rw [show 5 = 2*2+1 by decide,pow_succ,pow_mul,h,one_pow,one_mul] at t
    exact nx t
  obtain ⟨_,_,g,hg,og,dg⟩ := sl3PairGL2 H (p:=5) (.inl rfl) a b hx hy ne
  let k := g^3
  have ok : orderOf k = 2 := by unfold k; rw [orderOf_pow' _ (by decide : 3 ≠ 0),og]; decide
  have vk : k.val = -1 := by
    apply eq_neg_one_of_det_one_of_sq_eq_one
    · change (g.val^3).det = 1
      rw [det_pow,dg,one_pow]
    · exact congrArg Units.val (show k*k = 1 by rw [← sq]; exact orderOf_dvd_iff_pow_eq_one.mp ok.dvd)
    intro h
    have : k = 1 := Units.ext h
    rw [this,orderOf_one] at ok
    exact (by decide : (1 : ℕ) ≠ 2) ok
  have com : Commute k z := by
    change k*z = z*k
    apply Units.ext
    change k.val*z.val = z.val*k.val
    rw [vk,neg_mul,mul_neg,one_mul,mul_one]
  refine ⟨k*z,H.mul_mem (H.pow_mem hg 3) mz,?_, -(x.val.det^2),?_⟩
  · rw [com.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ok,oz]; decide),ok,oz]
  rw [Units.val_mul]
  rw [vk,vz,neg_mul,one_mul,neg_smul]
end
