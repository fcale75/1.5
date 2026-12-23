import ACSP.ReducedTensorPrime

/-! # The product of reduced schemes over a perfect field of positive characteristic -/
namespace ACSP.Inversion.PrimeProduct
open AlgebraicGeometry CategoryTheory Limits
noncomputable section
variable (r : ℕ) [Fact r.Prime] {k : Type} [Field k] [CharP k r] [PerfectRing k r]
include r
local notation "S" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
theorem reduced_specs {A B : CommRingCat.{0}} (f : Spec A ⟶ S) (g : Spec B ⟶ S)
    (ha : AlgebraicGeometry.IsReduced (Spec A)) (hb : AlgebraicGeometry.IsReduced (Spec B)) :
    AlgebraicGeometry.IsReduced (pullback f g) := by
  have := (affine_isReduced_iff A).mp ha
  have := (affine_isReduced_iff B).mp hb
  let := (Spec.preimage f).hom.toAlgebra
  let := (Spec.preimage g).hom.toAlgebra
  have := reduced_tensor r k A B
  rw [← Spec.map_preimage f, ← Spec.map_preimage g]
  exact isReduced_of_isOpenImmersion (pullbackSpecIso k A B).hom

set_option backward.isDefEq.respectTransparency false in
theorem reduced_product {X Y : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.IsReduced Y] (f : X ⟶ S) (g : Y ⟶ S) :
    AlgebraicGeometry.IsReduced (pullback f g) := by
  rw [IsReduced.iff_of_openCover _
    (Scheme.Pullback.openCoverOfLeftRight X.affineCover Y.affineCover f g)]
  rintro ⟨i,j⟩
  exact reduced_specs r (X.affineCover.f i ≫ f) (Y.affineCover.f j ≫ g)
    (isReduced_of_isOpenImmersion (X.affineCover.f i))
    (isReduced_of_isOpenImmersion (Y.affineCover.f j))

end
end ACSP.Inversion.PrimeProduct

namespace ACSP.Inversion.PrimeProduct
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory CartesianMonoidalCategory
open ProjectivePair.Cech.LocalFrameMap
noncomputable section
variable (r : ℕ) [Fact r.Prime] {k : Type} [Field k] [CharP k r] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [IsReduced X.left] [IsProper Y.hom]
include r
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

set_option backward.isDefEq.respectTransparency false in
theorem hom_of_points (f : X ⟶ Y)
    (h : ∀ x y : pt ⟶ X, (x * y) ≫ f = (x ≫ f) * (y ≫ f)) : IsMonHom f := by
  have : IsReduced (X ⊗ X).left := reduced_product r X.hom X.hom
  have : IsProper (X ⊗ X).hom := by
    change IsProper (Limits.pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  constructor
  · rw [one_eq_one,one_eq_one]
    have e := h 1 1
    rw [_root_.one_mul] at e
    exact mul_left_cancel (e.symm.trans (_root_.mul_one _).symm)
  · rw [mul_eq_mul,mul_eq_mul,comp_mul]
    apply proper_ext
    intro x
    rw [← Category.assoc,comp_mul,comp_mul,h]
    simp

end
end ACSP.Inversion.PrimeProduct
