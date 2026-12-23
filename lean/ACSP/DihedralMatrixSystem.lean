import ACSP.DihedralIdealArrows
import ACSP.DihedralSmallFirst

/-! # Matrix maps fixing a rational point and their two pullbacks -/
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

structure MatrixSystem (B : PicardAction incl I C) (Q : PicardSystem X C)
    (rat : z ≫ p = 𝟙 _) where
  act : Matrix I I O → (X ⟶ X)
  over : ∀ f, act f ≫ p = p
  fixed : ∀ f, z ≫ act f = z
  one : act 1 = 𝟙 X
  mul : ∀ f g, act (g*f) = act f ≫ act g
  classes : ∀ f a, Q.pullClass Q (act f) a = B.pull f a

namespace MatrixSystem
variable {rat : z ≫ p = 𝟙 _} (M : MatrixSystem B Q rat)
    [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]

omit [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p] in
theorem class_comp (f g : Mat) (a : C) (M : MatrixSystem B Q rat) :
    B.pull (g*f) a = B.pull f (B.pull g a) := by
  rw [← M.classes,← M.classes,← M.classes,M.mul,Q.pull_comp Q Q]

def regular {a b : C} (f : Mat) (r : B.pull f a = b) :=
  FirstPull.induced (M.over f) (Q.arrow rat (M.fixed f) ((M.classes f a).trans r))

def ideal {a b : C} (f : Mat) (r : B.pull f a = b) :=
  FirstPull.induced (M.over f) (Q.idealArrow rat (M.fixed f) ((M.classes f a).trans r))

theorem regular_id (a : C) (x : FirstPull.space p (Q.rep a)) :
    M.regular 1 (B.identity a) x = x := by
  have aux (f : X ⟶ X) (e : f = 𝟙 X) (v : f ≫ p = p) (u : z ≫ f = z)
      (r : Q.pullClass Q f a = a) : FirstPull.induced v (Q.arrow rat u r) x = x := by
    subst f
    rw [Q.arrow_one]
    exact FirstPull.induced_id x
  exact aux _ M.one _ _ _

theorem ideal_id (a : C) (x : FirstPull.space p (Q.vanishing rat a)) :
    M.ideal 1 (B.identity a) x = x := by
  have aux (f : X ⟶ X) (e : f = 𝟙 X) (v : f ≫ p = p) (u : z ≫ f = z)
      (r : Q.pullClass Q f a = a) : FirstPull.induced v (Q.idealArrow rat u r) x = x := by
    subst f
    rw [Q.ideal_one]
    exact FirstPull.induced_id x
  exact aux _ M.one _ _ _

end MatrixSystem
end
end ACSP.Arithmetic.Dihedral
