import ACSP.DihedralMatrixSystem

/-! # Pullback spaces for the bundle and the kernel of evaluation -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory Scheme.Modules
open Inversion Inversion.ProjectivePair.Cech PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
set_option maxHeartbeats 2000000
variable {k D O C I : Type} [Field k] [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup C] {incl : OrderEmbedding O D}
    [Fintype I] [DecidableEq I] {B : PicardAction incl I C}
    {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)}
    {z : Spec (CommRingCat.of k) ⟶ X} {Q : PicardSystem X C}
local notation "Mat" => Matrix I I O
open FirstPull
namespace MatrixSystem
variable {rat : z ≫ p = 𝟙 _} (M : MatrixSystem B Q rat)
    [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]

theorem regular_comp {a b c : C} (f g : Mat) (hf : B.pull f b = c) (hg : B.pull g a = b)
    (h : B.pull (g*f) a = c) (x : FirstPull.space p (Q.rep a)) :
    M.regular f hf (M.regular g hg x) = M.regular (g*f) h x := by
  unfold regular
  rw [← FirstPull.induced_comp (M.over g) (M.over f) (M.over (g*f)) (M.mul f g).symm,
    Q.arrow_comp rat (M.mul f g).symm (M.over (g*f)) _ _ (M.fixed (g*f)) _ _
      ((M.classes _ a).trans h)]

def regularSpaces : PullbackSpaces B k where
  space a := FirstPull.space p (Q.rep a)
  add _ := inferInstance
  mod _ := inferInstance
  pull := M.regular
  classes f g a := class_comp f g a M
  one := M.regular_id
  comp := M.regular_comp

theorem ideal_comp {a b c : C} (f g : Mat) (hf : B.pull f b = c) (hg : B.pull g a = b)
    (h : B.pull (g*f) a = c) (x : FirstPull.space p (Q.vanishing rat a)) :
    M.ideal f hf (M.ideal g hg x) = M.ideal (g*f) h x := by
  unfold ideal
  rw [← FirstPull.induced_comp (M.over g) (M.over f) (M.over (g*f)) (M.mul f g).symm,
    Q.ideal_comp rat (M.mul f g).symm (M.over (g*f)) _ _ (M.fixed (g*f)) _ _
      ((M.classes _ a).trans h)]

def idealSpaces : PullbackSpaces B k where
  space a := FirstPull.space p (Q.vanishing rat a)
  add _ := inferInstance
  mod _ := inferInstance
  pull := M.ideal
  classes f g a := class_comp f g a M
  one := M.ideal_id
  comp := M.ideal_comp

end MatrixSystem
end
end ACSP.Arithmetic.Dihedral
