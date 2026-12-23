import ACSP.SnapperSmallImage
import ACSP.SnapperVanishingTest

/-! # Homogeneity forces the Euler characteristic to vanish for a pullback with smaller image -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order MonObj
open Inversion.ProjectivePair Cech Cech.LocalFrameMap PicardSystem
noncomputable section
set_option maxHeartbeats 2400000
open scoped ENat
variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "o" => IsLocalRing.closedPoint k
variable {A : Type} [AddCommGroup A] (P : PicardSystem X.left A)
attribute [local instance] PicardProducts.c PicardProducts.a
open FiniteDegree Inversion Arithmetic.HamiltonSplit TateQuotient CurveMap
variable [CharP k 2]

def homogeneous : Prop := ∀ (a : A) (n : ℕ),
    Euler.chi P (n • a) = Euler.chi P a * (n:ℤ) ^ numericalDimension X

theorem zero_of_nonfinite (S : PicardProducts X) (h : homogeneous P)
    (a : A) (amp : ample (P.rep a)) (f : X ⟶ X) [IsMonHom f] (nf : ¬ IsFinite f.left) :
    Euler.chi P (P.pullClass P f.left a) = 0 := by
  obtain ⟨m,pos,e⟩ := small_image_difference P S a amp f nf
  have eq := e 0
  simp only [add_zero,h (m • P.pullClass P f.left a)] at eq
  have z := difference_detects _ _ eq
  rw [h] at z
  exact (mul_eq_zero.mp z).resolve_right (by positivity)

end
end ACSP.Polarization.Snapper
