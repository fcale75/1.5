import PicardEquivalence
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.IdentityComponent
import OAI.NumberTheory.Transcendence.Geo.QC.Projective
import GroupProjective

/-! # The universal family in I.3

For a proper integral commutative group over an algebraically closed field,
apply projectivity and representability to the same underlying scheme.
The universal property works over arbitrary parameter schemes.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
noncomputable section
set_option maxHeartbeats 2000000
variable {k : Type} [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

theorem group_represented [Smooth X.hom] : PicardFunctor.representedByLines X := by
  let : IsSFT X.hom := {}
  let Y : SchFT k := ⟨X.left,X.hom⟩
  have : ConnectedSpace Y.X := inferInstanceAs (ConnectedSpace X.left)
  have : Smooth Y.π := inferInstanceAs (Smooth X.hom)
  have : IsProjective Y.π := group_projective X
  have : QC.CohFinite.{0} := QC.CohFinite.assemblyStep
  obtain ⟨S⟩ := represented (X := Y)
  exact ⟨S.P, S.separated, S.lft, S.universal, fun T M => S.represents (T := T) M⟩

theorem poincare_proved (k : Type) [Field k] [IsAlgClosed k] : poincareExistence k :=
  StalkLines.poincare_of_representation fun G _ _ _ _ _ => group_represented G

end
end ACSP.Inversion.ProjectivePair.Cech
#print axioms ACSP.Inversion.ProjectivePair.Cech.group_projective
#print axioms ACSP.Inversion.ProjectivePair.Cech.group_represented
#print axioms ACSP.Inversion.ProjectivePair.Cech.poincare_proved
