import Poincare
import DualCriterion
import ACSP.DualDegreeExtension
import ACSP.PrimeProductCommutes
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualExists
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Tangent
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Rep
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Instance
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Representation

/-! # Existence, dimension and points of the closed dual in characteristic two -/
namespace ACSP.PicardDual
open AlgebraicGeometry CategoryTheory MonObj
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open ACSP.Polarization Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2000000
attribute [local implicit_reducible] AGp.over
variable {k : Type} [Field k]
open AGp

theorem hasDual_proved [IsAlgClosed k] [CharP k 2] : HasDual k := by
  intro X grp pr int B b P T
  have := Inversion.PrimeProduct.commutes X 2
  have := ACSP.smooth_group X
  let : IsSFT X.hom := {}
  let G := fromCommOver X
  have a : G.AbVar := group_abvar X
  have : DualExistence := dualExistence
  obtain ⟨E,p,h⟩ := DualExistence.exists_dual a
  have := a.projective
  have := a.smooth
  have : ConnectedSpace G.alg.X := inferInstanceAs (ConnectedSpace X.left)
  have : QC.CohFinite.{0} := QC.CohFinite.assemblyStep
  obtain ⟨S⟩ := represented (X := G.alg)
  have t : (G.overGrp : GrpObj X) = grp := overGrp_fromCommOver X
  rw [← t]
  exact from_component a h.right (DualExistence.dim h) h.rep (criterion h) S P T

end
end ACSP.PicardDual
#print axioms ACSP.PicardDual.hasDual_proved
