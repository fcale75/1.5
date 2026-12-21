import ACSP.ThetaOneMatrix
import ACSP.ThetaTangent

/-! # Testing the commutator on the matrix of the universal lift -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (φ : X ⟶ Y) [IsMonHom φ]
namespace ThetaScheme
variable {φ} (H : ThetaScheme φ)
open KernelCoordinates
variable [IsCommMonObj X] (D : KernelCoordinates φ)
local notation "R" => D.R
local notation "R₂" => D.R ⊗[k] D.R
local notation "R₃" => D.R ⊗[k] (D.R ⊗[k] D.R)

variable [IsLocalRing D.R] {J : Type} [Fintype J] [DecidableEq J]
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

variable (M : Matrix J J D.R) (unit : IsUnit M) (law : H.productLaw D M)


/-- The scalar relating the two possible products detects every nonzero
tangent vector at the origin in the first variable. -/
def MatrixTest : Prop :=
  ∀ a : (R₂)ˣ, M.map (includeLeft : D.R →ₐ[k] R₂) * M.map (includeRight : D.R →ₐ[k] R₂) =
    a.val • (M.map (includeRight : D.R →ₐ[k] R₂) * M.map (includeLeft : D.R →ₐ[k] R₂)) →
    ∀ f : D.R →ₗ[k] k, (∀ x y, f (x*y) = D.origin x * f y + D.origin y * f x) →
      contract f a.val = 0 → f = 0

include unit law in
theorem tangent_of_matrix (test : MatrixTest D M) : (H.threeRings D).TangentTest := by
  let W := H.threeRings D
  have hx : (H.extension R).q (H.sectionPoint D) = W.universal :=
    (H.lift_point (universal D)).choose_spec
  let P := W.point (H.sectionPoint D) hx
  refine ⟨D.origin,H.sectionPoint D,hx,test P.pairing ?_⟩
  let E := H.sectionsOfMatrix D M unit law
  have sq := congrArg E.σ P.law
  change E.σ (W.pull includeLeft (H.sectionPoint D) * W.pull includeRight (H.sectionPoint D)) =
    E.σ ((H.extension (R₂)).scalar P.pairing *
      (W.pull includeRight (H.sectionPoint D) * W.pull includeLeft (H.sectionPoint D))) at sq
  have hs : E.ρ (H.sectionPoint D) = M := H.evaluate_section D M
  rw [map_mul,map_mul,map_mul,E.scalar,E.pull,E.pull,Matrix.smul_mul,Matrix.one_mul,hs] at sq
  exact sq

end ThetaScheme
end
end ACSP.Inversion
