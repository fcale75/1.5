import ACSP.DihedralRowsFromOrder

/-! # The row data used in the cohomology calculation from the elliptic curve -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
namespace CurvePower.OrderGeometry
variable {D O A C : Type} [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup A] [AddCommGroup C] {m : ℕ}
    [IsAlgClosed k] {d : AbelianInvariants k}
    {V : CurvePower k O (Fin 3 ⊕ Fin m)} {P : PicardSystem V.E.left A}
    {a : A} (H : V.OrderGeometry P a) (inc : OrderEmbedding O D)
    (Q : PicardSystem V.X.left C) (law : AbelianLaws d)
    (one : d.dim V.E = 1) (pr : d.principal (X := V.E) (P.rep a))
    (t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ V.E) (two : t*t = 1)
    {s : Γ(P.rep a,⊤)} (cut : SectionDivisor.CutsOut (L := P.rep a) s (identityPoint V.E))

def originRows (t : pt ⟶ V.E) (two : t*t = 1) (one : d.dim V.E = 1)
    (cut : SectionDivisor.CutsOut (L := P.rep a) s (identityPoint V.E)) :
    EllipticRows (H.picard inc (V.polarization P Q a law pr H.full)) :=
  H.rows inc _ t two (origin_symmetric P cut (origin_not_dominant law one))

def data (one : d.dim V.E = 1)
    (cut : SectionDivisor.CutsOut (L := P.rep a) s (identityPoint V.E)) :
    RowData (H.originRows inc Q law pr t two one cut) d where
  V := V
  one := one
  A := A
  P := P
  Q := Q
  S := H.curve
  a := a
  principal := pr
  sep := H.sep
  t := t
  origin _ := rfl
  translate _ := rfl
  classes _ _ := rfl

end CurvePower.OrderGeometry
end
end ACSP.Arithmetic.Dihedral
