import ACSP.HamiltonPicardPullbacks
import ACSP.OddSplitRestriction

/-! # The action of integral isometries on pullbacks of the bundle -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory MonObj Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
open scoped Classical


variable {F I J k X₀ : Type} [Field F] [NumberField F] [Fintype I] [Field k] [CharP k 2]
    [AddCommGroup X₀] {W : TatePower F I k J} (q : TateQuotient W X₀)
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k]

set_option maxHeartbeats 1000000

variable {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} {C : SquareClass O A}
    {ev : O →+* AddMonoid.End X₀}

namespace PicardModel
variable {L : X.left.Modules} (M : PicardModel C ev L)

def isometryIso (u : O) (h : C.scales u 1) :
    (Scheme.Modules.pullback (M.f u).left).obj L ≅ L := by
  refine M.classes.baseIso u 1 h ≪≫ ?_
  unfold OddCohomology.bundle times
  rw [OddIndex.n_one,pow_one]
  exact (Scheme.Modules.pullbackId X.left).app L

def respectsIso : Prop :=
  ∀ f g : X ⟶ X, Nonempty ((Scheme.Modules.pullback f.left).obj L ≅
    (Scheme.Modules.pullback g.left).obj L) → M.pic.value f = M.pic.value g

omit [CharP k 2] [IsCommMonObj X] in
theorem isometry_precomp (classes : M.respectsIso) (u : O) (h : C.scales u 1)
    (f : X ⟶ X) : M.pic.value (f ≫ M.f u) = M.pic.value f := by
  apply classes
  exact ⟨(compositePull L (g := f.left) (f := (M.f u).left) rfl).symm ≪≫
    (Scheme.Modules.pullback f.left).mapIso (M.isometryIso u h)⟩

end PicardModel
end
end ACSP.Arithmetic.HamiltonSplit
