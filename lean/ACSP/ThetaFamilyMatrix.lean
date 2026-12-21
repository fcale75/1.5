import ACSP.ThetaLinearFamily
import ACSP.ThetaMatrixAction

/-! # The universal matrix from a representation of the theta group

Its scalar multiplication law is automatic. Intertwining operators on
vectors give the required matrix identity over the coordinate ring. -/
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
variable {V J : Type} [AddCommGroup V] [Module k V] [Fintype J] [DecidableEq J]
open Module Matrix
namespace LinearFamily
variable {H} [IsLocalRing D.R] (W : H.LinearFamily V) (b : Basis J k V)

def universalMatrix : Matrix J J D.R := W.matrices b D.R (H.sectionPoint D)

theorem unit : IsUnit (W.universalMatrix D b) := W.invertible b _

theorem evaluate_at_point (x : base k A ⟶ H.T) :
    H.evaluate D (W.universalMatrix D b) x = W.matrices b A x := by
  conv_rhs => rw [H.point_eq D x]
  rw [map_mul,W.matrix_scalar,Matrix.smul_mul,Matrix.one_mul,W.matrix_pull]
  rfl

theorem law : H.productLaw D (W.universalMatrix D b) := by
  unfold productLaw
  rw [W.evaluate_at_point D b,map_mul,W.matrix_pull,W.matrix_pull]
  rfl

theorem test [Nonempty J] [IsCommMonObj X] (center : H.scalarCentreAt (DualNumber k)) :
    MatrixTest D (W.universalMatrix D b) :=
  H.matrix_of_centre D _ (W.unit D b) (W.law D b) center

variable {m : X ⟶ X} (l : H.LiftOver m) (q : Module.End k V)

/-- The action of a bundle automorphism on V conjugates the theta
operators according to its action on the group of lifts. -/
def covariant : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A] (x : base k A ⟶ H.T) (v : A ⊗[k] V),
    q.baseChange A (W.act A x v) = W.act A (x ≫ l.act) (q.baseChange A v)

theorem intertwining (cov : W.covariant l q) :
    l.intertwines D (W.universalMatrix D b) (LinearMap.toMatrixAlgEquiv b q) := by
  have h : q.baseChange D.R * W.act D.R (H.sectionPoint D) =
      W.act D.R (H.sectionPoint D ≫ l.act) * q.baseChange D.R :=
    LinearMap.ext (cov D.R _)
  have e := congrArg (LinearMap.toMatrixAlgEquiv (b.baseChange D.R)) h
  rw [map_mul,map_mul,matrix_baseChange] at e
  unfold LiftOver.intertwines
  rw [W.evaluate_at_point D b]
  exact e

end LinearFamily
end
end ACSP.Inversion.ThetaScheme
