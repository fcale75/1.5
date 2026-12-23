import ACSP.DihedralExactPoint

/-! # Functoriality of the evaluation sequence for all matrices -/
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

omit [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p] in
theorem boundary_fixed (a : C) (f : Mat) (h : B.pull f a = a) (s : k) :
    M.ideal f h (Q.atBoundary rat a s) = Q.atBoundary rat a s := by
  let v := Q.sequenceMap rat (M.fixed f) ((M.classes f a).trans h)
  let e := PointImage.short (Q.evaluate rat a)
  have eq := connecting_natural (M.over f) e e v (Q.atPoint rat s)
  have w : v.τ₃.app ⊤ (Q.atPoint rat s) = Q.atPoint rat s :=
    PointImage.act_global (M.fixed f) (N := Q.fiberZero z) (Q.atPoint rat s)
  rw [w] at eq
  exact eq

omit [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p] in
theorem forget_natural {a b : C} (f : Mat) (h : B.pull f a = b)
    (x : space p (Q.vanishing rat a)) :
    Q.forgetPoint rat b (M.ideal f h x) = M.regular f h (Q.forgetPoint rat a x) :=
  coefficient_natural (M.over f) (Q.includeVanishing rat a) (Q.includeVanishing rat b)
    _ _ (Q.ideal_square rat (M.fixed f) ((M.classes f a).trans h)).symm x

def origin (a : C) :
    OriginSequence M.regularSpaces M.idealSpaces a (Sections p (Q.rep a) ⊤) where
  ev := Q.evalSections rat a
  connect := Q.atBoundary rat a
  forget := Q.forgetPoint rat a
  before := Q.exact_value rat a
  middle := Q.exact_forget rat a
  after := Q.forget_onto rat a
  fibre := M.boundary_fixed a
  natural := M.forget_natural

end MatrixSystem
end
end ACSP.Arithmetic.Dihedral
