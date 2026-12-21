import ACSP.ThetaCechMatrix

/-! # Conjugation is unchanged when the bundle isomorphism is rescaled -/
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

variable {H} {m : X ⟶ X} (l : H.LiftOver m) (M : Matrix J J D.R)


omit [IsCommMonObj X] [DecidableEq J] in
theorem LiftOver.intertwines_smul {Q : Matrix J J k} (h : l.intertwines D M Q) (c : k) :
    l.intertwines D M (c • Q) := by
  have e : (c • Q).map (algebraMap k D.R) =
      algebraMap k D.R c • Q.map (algebraMap k D.R) := by
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,_root_.map_mul]
  unfold intertwines at *
  rw [e,Matrix.smul_mul,Matrix.mul_smul,h]

end ThetaScheme
end
end ACSP.Inversion
