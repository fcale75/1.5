import ACSP.DihedralAxisDominance

/-! # The origin divisor on the curve supplies the comparison on the square -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {D O C : Type} [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup C] {incl : OrderEmbedding O D} {m : ℕ}
    {B : PicardAction incl (Fin 3 ⊕ Fin m) C} {R : EllipticRows B}
    {d : AbelianInvariants k} [IsAlgClosed k]
namespace RowData
variable (G : RowData R d) {L : Type} [AddCommGroup L]
    (S : PicardSystem (G.V.E ⨯ G.V.E).left L)
open FirstPull PointRestriction CurveSquare
open SectionDivisor

def axisComparison (basis : k ≃ₗ[k] functionsSpace G.V.E)
    {s : Γ(G.P.rep G.a,⊤)} (cut : CutsOut s (identityPoint G.V.E)) :
    G.divisorComparison S := by
  have := CurveSquare.integral G.V.E
  let i : (Scheme.Modules.pullback (prod.snd : G.V.E ⨯ G.V.E ⟶ G.V.E).left).obj
      (G.P.rep G.a) ≅ S.rep (G.yClass S) :=
    G.P.comparison S _ _
  exact kernelIso (axis_cut G.V.E i cut) (G.axisIso S) (S.line _)
    (axis_not_dominant G.V.E basis)

end RowData
end
end ACSP.Arithmetic.Dihedral
