import ACSP.ThetaMatrixProduct

/-! # Constructing the weight-one representation from one invertible matrix -/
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

omit [IsCommMonObj X] in
include unit law in
theorem evaluate_one (A : Type) [CommRing A] [Algebra k A] :
    H.evaluate D M (1 : base k A ⟶ H.T) = 1 := by
  let f := H.coordinate D (1 : base k A ⟶ H.T)
  have inv : IsUnit (M.map f) := unit.map (f.toRingHom.mapMatrix)
  apply inv.mul_left_inj.mp
  rw [Matrix.one_mul,← H.evaluate_pull D M f,← H.evaluate_mul D M law,_root_.one_mul]

def representation (A : Type) [CommRing A] [Algebra k A] :
    (base k A ⟶ H.T) →* Matrix J J A where
  toFun := H.evaluate D M
  map_one' := H.evaluate_one D M unit law A
  map_mul' := H.evaluate_mul D M law

def sectionsOfMatrix : (H.threeRings D).Sections J where
  ρ := H.representation D M unit law R
  σ := H.representation D M unit law R₂
  pull i x := H.evaluate_natural D M i x
  scalar a := by
    change H.evaluate D M (H.scalar (R₂) a) = a.val • 1
    simpa only [_root_.mul_one,H.evaluate_one D M unit law] using
      H.evaluate_scalar D M a (1 : base k (R₂) ⟶ H.T)

omit [IsCommMonObj X] [Fintype J] [DecidableEq J] in
theorem evaluate_section :
    H.evaluate D M (H.sectionPoint D) = M := by
  have e : H.pull (AlgHom.id k D.R) (H.sectionPoint D) = H.sectionPoint D := by
    change change (AlgHom.id k D.R) ≫ _ = _
    have id : change (AlgHom.id k D.R) = 𝟙 (base k D.R) :=
      (algSpec (CommRingCat.of k)).map_id _
    rw [id,Category.id_comp]
  have h := H.evaluate_pull D M (AlgHom.id k D.R)
  rw [e] at h
  exact h

end ThetaScheme
end
end ACSP.Inversion
