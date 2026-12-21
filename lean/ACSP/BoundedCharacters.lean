import ACSP.InvariantDual

/-! # Characters that factor through a fixed abelian quotient -/
namespace ACSP.Kernel
noncomputable section
variable {E C A : Type} [Group E] [Group C] [TopologicalSpace C]
    [MulDistribMulAction E C] [CommGroup A]

theorem characters_dvd_image (φ : C →* A) (K : AddSubgroup (circleGroup E C))
    (kill : ∀ f ∈ K, ∀ x, φ x = 1 → f.val x = 0) :
    Nat.card K ∣ Nat.card A := by
  by_cases zero : Nat.card A = 0
  · rw [zero]
    exact dvd_zero _
  have := Nat.finite_of_card_ne_zero zero
  let s : φ.range → C := Function.surjInv φ.rangeRestrict_surjective
  have hs (z : φ.range) : φ (s z) = z.val :=
    congrArg Subtype.val (Function.surjInv_eq φ.rangeRestrict_surjective z)
  have same (f : K) (x y : C) (eq : φ x = φ y) : f.val.val x = f.val.val y := by
    have h := f.val.property.1 (x*y⁻¹) y
    rw [inv_mul_cancel_right,kill _ f.property (x*y⁻¹) (by rw [map_mul,map_inv,eq,mul_inv_cancel]),
      zero_add] at h
    exact h
  let χ (f : K) : AddChar (Additive φ.range) _root_.Circle :=
    { toFun := fun z => AddCircle.toCircle (f.val.val (s z.toMul))
      map_zero_eq_one' := by
        change AddCircle.toCircle (f.val.val (s 1)) = 1
        rw [kill _ f.property _ (hs 1),AddCircle.toCircle_zero]
      map_add_eq_mul' := by
        intro z w
        change AddCircle.toCircle (f.val.val (s (z.toMul*w.toMul))) = _
        rw [same f _ (s z.toMul * s w.toMul) (by rw [map_mul,hs,hs,hs]; rfl),
          f.val.property.1,AddCircle.toCircle_add] }
  let b : K →+ AddChar (Additive φ.range) _root_.Circle := AddMonoidHom.mk' χ (by
    intro f g
    apply AddChar.ext
    intro z
    rw [AddChar.add_apply]
    exact AddCircle.toCircle_add (f.val.val (s z.toMul)) (g.val.val (s z.toMul)))
  have inj : Function.Injective b := by
    intro f g eq
    apply Subtype.ext
    apply Subtype.ext
    funext x
    have e : φ x = φ (s (φ.rangeRestrict x)) := (hs (φ.rangeRestrict x)).symm
    rw [same f _ _ e,same g _ _ e]
    apply (AddCircle.homeomorphCircle (by norm_num : (1:ℝ) ≠ 0)).injective
    rw [AddCircle.homeomorphCircle_apply,AddCircle.homeomorphCircle_apply]
    exact DFunLike.congr_fun eq (Additive.ofMul (φ.rangeRestrict x))
  let := Fintype.ofFinite (Additive φ.range)
  have dvd := AddSubgroup.card_dvd_of_injective b inj
  rw [Nat.card_congr (AddChar.circleEquivComplex (α := Additive φ.range)).toEquiv,
    Nat.card_eq_fintype_card (α := AddChar _ ℂ),AddChar.card_eq,← Nat.card_eq_fintype_card] at dvd
  exact dvd.trans φ.range.card_subgroup_dvd_card

end
end ACSP.Kernel
