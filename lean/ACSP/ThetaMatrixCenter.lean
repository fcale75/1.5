import ACSP.ThetaScalarCenter
import ACSP.ThetaMatrixPairing

/-! # The commutator of a matrix action of weight one

The scalar read from the matrix relation is the actual commutator
in the theta group. A nonempty basis suffices to see every scalar. -/
namespace ACSP.Inversion.ThetaScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel TensorProduct KernelCoordinates
open Algebra.TensorProduct (productMap includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ]
    (H : ThetaScheme φ) (D : KernelCoordinates φ)
local notation "R₂" => D.R ⊗[k] D.R
variable {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
open Matrix
variable [IsLocalRing D.R] [IsCommMonObj X]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]

theorem commutator_unique (U : (H.threeRings D).Sections J)
    (a : (R₂)ˣ)
    (rel : (U.ρ (H.sectionPoint D)).map (includeLeft : D.R →ₐ[k] R₂) *
        (U.ρ (H.sectionPoint D)).map (includeRight : D.R →ₐ[k] R₂) =
      a.val • ((U.ρ (H.sectionPoint D)).map (includeRight : D.R →ₐ[k] R₂) *
        (U.ρ (H.sectionPoint D)).map (includeLeft : D.R →ₐ[k] R₂))) :
    a = (H.sectionPair D).pairing := by
  let W := H.threeRings D
  let x := H.sectionPoint D
  let y := W.pull includeRight x * W.pull includeLeft x
  have eq := congrArg U.σ (H.sectionPair D).law
  change U.σ (W.pull includeLeft x * W.pull includeRight x) =
    U.σ ((H.extension (R₂)).scalar (H.sectionPair D).pairing * y) at eq
  rw [map_mul,U.pull,U.pull,map_mul,U.scalar,smul_mul_assoc,_root_.one_mul] at eq
  have t : a.val • U.σ y = (H.sectionPair D).pairing.val • U.σ y := by
    refine Eq.trans ?_ eq
    unfold y
    rw [map_mul,U.pull,U.pull]
    exact rel.symm
  have s := congrArg (fun m => m * U.σ y⁻¹) t
  rw [Matrix.smul_mul,Matrix.smul_mul,← map_mul,mul_inv_cancel,map_one] at s
  obtain ⟨j⟩ := ‹Nonempty J›
  apply Units.ext
  simpa using congrArg (fun m : Matrix J J (R₂) => m j j) s

theorem matrix_of_centre (M : Matrix J J D.R) (unit : IsUnit M) (law : H.productLaw D M)
    (center : H.scalarCentreAt (DualNumber k)) : MatrixTest D M := by
  intro a rel
  have ea : a = (H.sectionPair D).pairing := by
    apply H.commutator_unique D (H.sectionsOfMatrix D M unit law)
    change (H.evaluate D M (H.sectionPoint D)).map _ *
        (H.evaluate D M (H.sectionPoint D)).map _ =
      a.val • ((H.evaluate D M (H.sectionPoint D)).map _ *
        (H.evaluate D M (H.sectionPoint D)).map _)
    rw [evaluate_section]
    exact rel
  rw [ea]
  exact H.derivative_injective D center

end
end ACSP.Inversion.ThetaScheme
