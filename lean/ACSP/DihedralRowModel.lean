import ACSP.DihedralRowData

/-! # Both actions on cohomology from the curve and the classes on its power -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

variable {k D O C : Type} [Field k] [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup C] {incl : OrderEmbedding O D} {m : ℕ}
    {B : PicardAction incl (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (d : AbelianInvariants k) [IsAlgClosed k]

namespace RowData
variable {R d} (G : RowData R d)

abbrev ordinary : PullbackSpaces B k := G.system.regularSpaces

abbrev pointed : PullbackSpaces B k := G.system.idealSpaces

abbrev model : ProductModel R G.ordinary d where
  E := G.V.E
  one := G.one
  X := G.V.X
  p := G.V.p
  prod := G.V.prod
  A := G.A
  P := G.P
  Q := G.Q
  S := G.S
  a := G.a
  principal := G.principal
  sep := G.sep
  t := G.t
  row := G.V.row
  axis := G.V.axis
  origin := G.origin
  translate := G.translate
  first b := FirstPull.identify G.V.X.hom (G.Q.rep b)

def curve : G.model.CurveAction where
  endo := G.V.endo
  realize := G.V.single
  points := G.V.points

theorem realizes {a b : C} (f : Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) O)
    (e : B.pull f a = b) : G.model.realizes (G.model.matrixMap f) (G.ordinary.pull f e) := by
  let u := G.system.fixed f
  let r := (G.system.classes f a).trans e
  let rat := OddCohomology.identity_rat (X := G.V.X)
  exact ⟨G.Q.normalIso rat u r,fun x =>
    FirstPull.induced_apply (G.system.over f) (G.Q.arrow rat u r) x⟩

end RowData
end
end ACSP.Arithmetic.Dihedral
