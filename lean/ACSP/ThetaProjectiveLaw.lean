import ACSP.ThetaCechMatrix
import ACSP.ProjectiveTheta

/-! # Forgetting the scalar in the product of two universal lifts -/
namespace ACSP.Inversion.ThetaScheme
open AlgebraicGeometry CategoryTheory MonObj Module TensorProduct
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace
open ACSP.TwoLines.FiniteKernel KernelCoordinates
open Algebra.TensorProduct (includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] {H : ThetaScheme φ}
    {C : FirstSpace k} {V : Type} [AddCommGroup V] [Module k V] {j : V ≃ₗ[k] C.H1}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {U : BaseChange j A} {W : BaseChange j B}
    {J : Type} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1000000

variable (D : KernelCoordinates φ) [IsLocalRing D.R]
local notation "R₂" => D.R ⊗[k] D.R

namespace BundleRealization
variable {D} (G : BundleRealization D H j) (b : Basis J k V)


def projective : ProjectiveTheta D J where
  M := (G.unit b).unit
  law := by
    let z : base k (R₂) ⟶ H.T := H.pull includeLeft (H.sectionPoint D) *
      H.pull includeRight (H.sectionPoint D)
    have e : H.coordinate D z = D.delta := by
      unfold coordinate z
      rw [map_mul,section_over,section_over]
      rfl
    refine ⟨H.coefficient D z,Units.ext ?_⟩
    change (G.matrix b).map (includeLeft : D.R →ₐ[k] R₂) *
      (G.matrix b).map (includeRight : D.R →ₐ[k] R₂) =
      Matrix.scalar J (H.coefficient D z).val * (G.matrix b).map D.delta
    rw [Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,Matrix.smul_mul,Matrix.one_mul]
    have l : H.evaluate D (G.matrix b) z = _ := G.law b
    rw [evaluate,e] at l
    exact l.symm

end BundleRealization
end
end ACSP.Inversion.ThetaScheme
