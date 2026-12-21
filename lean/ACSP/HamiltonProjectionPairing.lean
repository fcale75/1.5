import ACSP.HamiltonProjectionValue
import ACSP.LineTensorTransport

/-! # Applying the tensor product law in the Picard group to the two projections -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory MonObj Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
open scoped Classical


variable {F I k X₀ : Type} [Field F] [NumberField F] [Fintype I] [Field k]
    [AddCommGroup X₀]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k]

set_option maxHeartbeats 1000000

variable {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} {C : SquareClass O A}
    {ev : O →+* AddMonoid.End X₀}

namespace PicardModel
variable {L : X.left.Modules} (M : PicardModel C ev L)



/-- A sum of classes of pullbacks is realized by their tensor product. -/
def tensorLaw : Prop :=
  ∀ f g h : X ⟶ X, M.pic.value f + M.pic.value g = M.pic.value h →
    Nonempty (TensorPairing ((Scheme.Modules.pullback f.left).obj L)
      ((Scheme.Modules.pullback g.left).obj L) ((Scheme.Modules.pullback h.left).obj L))

def projection_pairing (a : O) (b : Module.Basis J' ℚ F) (d : I → Fˣ) (i : I) (n : ℕ)
    (pol : C.polar C.L = n • polarization b d) (pr : a.val = factorProjection J' i)
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] (p : X ⟶ Y) [IsMonHom p]
    (j : Y ⟶ X) (split : j ≫ p = 𝟙 Y)
    (proj : ∀ z : X₀, M.points (.ofAdd z) ≫ p ≫ j = M.points (.ofAdd (z - ev a z)))
    {N : Y.left.Modules} (restriction : N ≅ (Scheme.Modules.pullback j.left).obj L)
    (law : M.tensorLaw) :
    TensorPairing ((Scheme.Modules.pullback (Projection.first p j split).left).obj
      ((Scheme.Modules.pullback (Projection.inclusion p).left).obj L))
      ((Scheme.Modules.pullback p.left).obj N) L := by
  let e := M.projection_value a b d i n pol pr p j split proj
  let T := (law _ _ _ e).some
  exact T.transport
    (compositePull L (g := (Projection.first p j split).left)
      (f := (Projection.inclusion p).left) rfl)
    ((Scheme.Modules.pullback p.left).mapIso restriction ≪≫
      compositePull L (g := p.left) (f := j.left) rfl)
    ((Scheme.Modules.pullbackId X.left).app L)

end PicardModel

end
end ACSP.Arithmetic.HamiltonSplit
