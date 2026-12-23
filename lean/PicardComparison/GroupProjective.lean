import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
import OAI.NumberTheory.Transcendence.Geo.An.GeomTest

/-! # Projectivity of the smooth proper integral groups in Theorem A -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
noncomputable section
set_option maxHeartbeats 2000000
variable {k : Type} [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]

theorem group_abvar [IsSFT X.hom] : (AGp.fromCommOver X).AbVar := by
  let D := AGp.fromCommOver X
  have geo : GeometricallyConnected X.hom :=
    (Scheme.Hom.geometricallyConnected_iff_of_algClosed (K := k) X.hom).mpr
      (inferInstanceAs (ConnectedSpace X.left))
  have good : D.Good := ⟨inferInstanceAs (Smooth X.hom),geo⟩
  exact (D.abVar_iff_of_field).mpr ⟨inferInstanceAs (IsProper X.hom),good.geomIntegral⟩

theorem group_projective : IsProjective X.hom := by
  let : IsSFT X.hom := {}
  exact (group_abvar X).projective

end
end ACSP.Inversion.ProjectivePair.Cech
#print axioms ACSP.Inversion.ProjectivePair.Cech.group_projective
