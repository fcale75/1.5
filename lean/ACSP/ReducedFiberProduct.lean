import ACSP.ReducedTensorSquare

/-! # The product of reduced schemes over a perfect field of characteristic two -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory Limits
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [PerfectRing k 2]
local notation "S" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
theorem reduced_specs {A B : CommRingCat.{0}} (f : Spec A ⟶ S) (g : Spec B ⟶ S)
    (ha : AlgebraicGeometry.IsReduced (Spec A)) (hb : AlgebraicGeometry.IsReduced (Spec B)) :
    AlgebraicGeometry.IsReduced (pullback f g) := by
  have := (affine_isReduced_iff A).mp ha
  have := (affine_isReduced_iff B).mp hb
  let := (Spec.preimage f).hom.toAlgebra
  let := (Spec.preimage g).hom.toAlgebra
  have := reduced_tensor k A B
  rw [← Spec.map_preimage f, ← Spec.map_preimage g]
  exact isReduced_of_isOpenImmersion (pullbackSpecIso k A B).hom

set_option backward.isDefEq.respectTransparency false in
theorem reduced_product {X Y : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.IsReduced Y] (f : X ⟶ S) (g : Y ⟶ S) :
    AlgebraicGeometry.IsReduced (pullback f g) := by
  rw [IsReduced.iff_of_openCover _
    (Scheme.Pullback.openCoverOfLeftRight X.affineCover Y.affineCover f g)]
  rintro ⟨i,j⟩
  exact reduced_specs (X.affineCover.f i ≫ f) (Y.affineCover.f j ≫ g)
    (isReduced_of_isOpenImmersion (X.affineCover.f i))
    (isReduced_of_isOpenImmersion (Y.affineCover.f j))

end
end ACSP.Inversion.SquareZero
