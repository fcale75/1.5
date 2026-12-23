import ACSP.ExteriorAmple
import ACSP.DihedralIntegralProduct
import SquareFormula
import Poincare

namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
noncomputable section
set_option maxHeartbeats 2500000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem (X ⊗ X).left B)
local notation "π₁" => (CartesianMonoidalCategory.fst X X : X ⊗ X ⟶ X)
local notation "π₂" => (CartesianMonoidalCategory.snd X X : X ⊗ X ⟶ X)

open OAI.NumberTheory.Transcendence

omit [CharP k 2] in
theorem integral_square : AlgebraicGeometry.IsIntegral (X ⊗ X).left := by
  let : IsSFT X.hom := {}
  have := ACSP.smooth_group X
  have hi : GeometricallyIntegral X.hom := (group_abvar X).toGood.geomIntegral
  have := product_integral X X
  exact GeometricallyIntegral.isIntegral_of_subsingleton (X ⊗ X).hom

omit [CharP k 2] [IsAlgClosed k] [GrpObj X] [IsCommMonObj X] [IsProper X.hom]
  [AlgebraicGeometry.IsIntegral X.left] in
include Q in
theorem ample_square (a : A) (amp : ample (P.rep a)) : HasAmple (X ⊗ X) := by
  let p : Bool → (X ⊗ X ⟶ X) := fun b => if b then π₁ else π₂
  have prod : Nonempty (IsLimit (Fan.mk (f := fun _ : Bool => X) (X ⊗ X) p)) := by
    refine ⟨Fan.IsLimit.mk _ (fun s => CartesianMonoidalCategory.lift (s.proj true) (s.proj false)) ?_ ?_⟩
    · intro s j
      cases j <;> simp [p]
    · intro s m hm
      apply CartesianMonoidalCategory.hom_ext
      · simpa [p] using hm true
      · simpa [p] using hm false
  exact ⟨_,ample_exterior p prod.some P Q (fun _ => a) (fun _ => amp)⟩
end
end ACSP.Polarization.Snapper
