import ACSP.ThetaScheme

/-! # One theta group on the kernel, its square and its cube -/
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

def universal := D.pointEquivalence D.R (AlgHom.id k D.R)

omit [IsCommMonObj X] in
theorem universal_pull {A : Type} [CommRing A] [Algebra k A] (f : D.R →ₐ[k] A) :
    pullPoint φ f (universal D) = D.pointEquivalence A f := by
  rw [universal,← D.natural,AlgHom.comp_id]

omit [IsCommMonObj X] in
theorem universal_sum : pullPoint φ D.delta (universal D) =
    pullPoint φ includeLeft (universal D) * pullPoint φ includeRight (universal D) := by
  rw [universal_pull,universal_pull,universal_pull,delta,Equiv.apply_symm_apply]

/-- A local section through the closed point trivializes the line of
lifts over the kernel. Fix one such trivialization. -/
def threeRings [IsLocalRing D.R] :
    ThetaBaseChange (H.extension R) (H.extension R₂) (H.extension R₃) where
  Δ := D.delta
  universal := universal D
  line := D.R
  lift _ := (H.lift_point (universal D)).choose
  over _ := (H.lift_point (universal D)).choose_spec
  pull := H.pull
  points := pullPoint φ
  natural i x := Subtype.ext (Category.assoc (change i) x H.projection)
  scalars := H.natural
  add_points := universal_sum D
  commute := Commute.all _ _
  double := H.pull
  direct := H.pull
  comp i j x := by
    change change i ≫ change j ≫ x = change (i.comp j) ≫ x
    rw [change_comp,Category.assoc]
  scalars' := H.natural

end ThetaScheme
end
end ACSP.Inversion
