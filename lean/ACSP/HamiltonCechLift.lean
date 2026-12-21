import ACSP.HamiltonCechData
import ACSP.OddSliceTranslation
import ACSP.PrimeFactorSections

/-! # The actual bundle lift and the action on each subspace of the limit -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
open scoped Classical

variable {F I J k X₀ : Type} [Field F] [NumberField F] [Fintype I] [Field k] [CharP k 2]
    [AddCommGroup X₀] {W : TatePower F I k J} (q : TateQuotient W X₀)
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] {L : X.left.Modules}
    [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k]
    {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} {C : SquareClass O A}
    {ev : O →+* AddMonoid.End X₀}
    (G : CechData X L) (M : PicardModel C ev L)
set_option maxHeartbeats 1200000

namespace CechData

def toLevel (j : OddIndex) :
    OddCohomology.H G.cover L j ≃ₗ[k] ((G.levels q M).level j).space :=
  M.identifyLevel q G.cover G.affine G.odd G.line j

def toInitial :
    firstCohomology X.hom G.cover L ≃ₗ[k] ((G.levels q M).level 1).space :=
  initial G.cover L G.affine G.odd G.line

theorem include_base (j : OddIndex) (x : firstCohomology X.hom G.cover L) :
    includeOne (G.levels q M) j (G.toInitial q M x) =
      G.toLevel q M j (fromBase G.cover L G.affine j x) :=
  Subtype.ext (initial_at G.cover L G.affine G.odd G.line j x).symm

omit [CharP k 2] [IsAlgClosed k] in
include G in
theorem lift_point (j : OddIndex) (x : X₀) (e : j.n^2 • x = 0) :
    ∃ g : (motions M.points j).Pair (OddCohomology.bundle L j), g.x.toAdd.val = x := by
  let t : PointGroup X₀ j := .ofAdd ⟨x,e⟩
  obtain ⟨g,hg⟩ := (M.translations G.line).surj j t
  exact ⟨g,congrArg (fun a : PointGroup X₀ j => a.toAdd.val) hg⟩

theorem lift_action (j : OddIndex) (g : (motions M.points j).Pair (OddCohomology.bundle L j))
    (x : OddCohomology.H G.cover L j) :
    letI := g.iso
    ((G.levels q M).level j).ρ g (G.toLevel q M j x) =
      G.toLevel q M j (thetaOnFirst X.hom G.cover (G.affine j) g.lift g.over x) :=
  ((M.translations G.line).act j).level_action G.cover (G.affine j)
    (G.toLevel q M j) ((M.translations G.line).symmetry G.line j) g x

end CechData

end
end ACSP.Arithmetic.HamiltonSplit

