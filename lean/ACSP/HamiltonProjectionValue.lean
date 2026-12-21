import ACSP.HamiltonProjectorClass
import ACSP.HamiltonIsometryIso
import ACSP.OddProjectionKernel

/-! # The Picard class on the actual kernel and complementary projections -/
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


theorem value_of_action (a : O) (f : X ⟶ X)
    (act : ∀ z : X₀, M.points (.ofAdd z) ≫ f = M.points (.ofAdd (ev a z))) :
    M.pic.value f = C.pull a (C.L+C.L) := by
  have e : f.left = (M.f a).left :=
    OddCohomology.detect M.points f (M.f a) (fun z => (act z).trans (M.realizes a z).symm)
  have h : f = M.f a := by ext1; exact e
  rw [h,M.agrees]

theorem projection_value (a : O) (b : Module.Basis J' ℚ F) (d : I → Fˣ) (i : I) (n : ℕ)
    (pol : C.polar C.L = n • polarization b d) (pr : a.val = factorProjection J' i)
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] (p : X ⟶ Y) [IsMonHom p]
    (j : Y ⟶ X) (split : j ≫ p = 𝟙 Y)
    (proj : ∀ z : X₀, M.points (.ofAdd z) ≫ p ≫ j = M.points (.ofAdd (z - ev a z))) :
    M.pic.value (Projection.first p j split ≫ Projection.inclusion p) +
      M.pic.value (p ≫ j) = M.pic.value (𝟙 X) := by
  rw [M.value_of_action a _ ?_,M.value_of_action (1-a) _ ?_,M.value_of_action 1 _ ?_,
    C.projector_sum a b d i n pol pr,C.identity_pull]
  · intro z
    rw [Category.comp_id,map_one]
    rfl
  · intro z
    rw [map_sub,map_one]
    exact proj z
  · intro z
    rw [Projection.first_inclusion,GrpObj.comp_div,Category.comp_id,proj,← map_div,
      ← ofAdd_sub,sub_sub_cancel]

end PicardModel

end
end ACSP.Arithmetic.HamiltonSplit
