import ACSP.DomainTensorField
import ACSP.GroupChartDimension
import ACSP.ReducedFiberProduct

/-! # Base change of an affine integral chart to a field extension -/
namespace ACSP.CurveDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical TensorProduct
variable {k : Type} [Field k] [IsAlgClosed k]
set_option maxHeartbeats 2400000

local notation "S" => Spec (CommRingCat.of k)
set_option backward.isDefEq.respectTransparency false in
theorem integral_spec {A : CommRingCat.{0}} {K : Type} [Field K]
    (f : Spec A ⟶ S) [LocallyOfFiniteType f] (g : Spec (CommRingCat.of K) ⟶ S)
    (ha : AlgebraicGeometry.IsIntegral (Spec A)) :
    AlgebraicGeometry.IsIntegral (pullback f g) := by
  have := (affine_isIntegral_iff A).mp ha
  let := (Spec.preimage f).hom.toAlgebra
  let := (Spec.preimage g).hom.toAlgebra
  have ef : LocallyOfFiniteType (Spec.map (Spec.preimage f)) := by
    rw [Spec.map_preimage]; infer_instance
  have : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := Spec.preimage f)).mp ef)
  have := tensor_domain k A K
  rw [← Spec.map_preimage f,← Spec.map_preimage g]
  exact AlgebraicGeometry.IsIntegral.of_isIso (pullbackSpecIso k A K).inv

theorem integral_affine {U : Scheme} [IsAffine U] [AlgebraicGeometry.IsIntegral U]
    {K : Type} [Field K] (f : U ⟶ S) [LocallyOfFiniteType f]
    (g : Spec (CommRingCat.of K) ⟶ S) :
    AlgebraicGeometry.IsIntegral (pullback f g) := by
  have : AlgebraicGeometry.IsIntegral (pullback (U.isoSpec.inv ≫ f) g) :=
    integral_spec _ _ (AlgebraicGeometry.IsIntegral.of_isIso U.isoSpec.hom)
  let e := pullbackRightPullbackFstIso f g U.isoSpec.inv
  have : AlgebraicGeometry.IsIntegral (pullback U.isoSpec.inv (pullback.fst f g)) :=
    AlgebraicGeometry.IsIntegral.of_isIso e.inv
  exact AlgebraicGeometry.IsIntegral.of_isIso (pullback.snd U.isoSpec.inv (pullback.fst f g))

end
end ACSP.CurveDegree
