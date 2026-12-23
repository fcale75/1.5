import ACSP.DihedralOrderPair
import ACSP.IntegralPowers

/-! # Geometric integrality of products over a field -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory
noncomputable section
variable {k : Type} [Field k] (E : Over (Spec (CommRingCat.of k))) [GrpObj E]
set_option maxHeartbeats 3200000

theorem base_integral (X : Scheme.{0}) : GeometricallyIntegral (𝟙 X) := by
  constructor
  intro K _ y Z f g h
  have : IsIso g := h.isIso_snd_of_isIso
  exact AlgebraicGeometry.IsIntegral.of_isIso (inv g)

omit [GrpObj E] in
theorem product_integral (Y : Over (Spec (CommRingCat.of k)))
    [GeometricallyIntegral E.hom] [GeometricallyIntegral Y.hom] [IsProper E.hom] :
    GeometricallyIntegral (E ⊗ Y).hom := by
  rw [Over.tensorObj_hom]
  constructor
  intro K _ y Z f g h
  have hi : AlgebraicGeometry.IsIntegral (pullback E.hom y) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback E.hom y) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd E.hom y)
  let u := pullbackRightPullbackFstIso E.hom y (pullback.fst E.hom Y.hom)
  let v := pullbackRightPullbackFstIso E.hom Y.hom (pullback.fst E.hom y)
  let w := pullbackSymmetry (pullback.fst E.hom y) (pullback.fst E.hom Y.hom)
  exact AlgebraicGeometry.IsIntegral.of_isIso
    (v.symm ≪≫ w ≪≫ u ≪≫ h.isoPullback.symm).hom

end
end ACSP.Inversion.ProjectivePair.Cech
