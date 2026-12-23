import ACSP.DihedralDivisorRestrictionKernel
import ACSP.DihedralSurfaceFromDivisor

/-! # The only divisor comparison needed on the square is the kernel for the first axis -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

namespace CurveSquare
variable (E : Over (Spec (CommRingCat.of k))) [GrpObj E]

def xAxis : E ⟶ E ⨯ E := prod.lift (𝟙 E) 1

theorem xAxis_origin : (1 : pt ⟶ E) ≫ xAxis E = origin E := by
  apply prod.hom_ext
  · rw [Category.assoc,xAxis,prod.lift_fst,Category.comp_id,origin,prod.lift_fst]
  rw [Category.assoc,xAxis,prod.lift_snd,comp_one,origin,prod.lift_snd]

end CurveSquare

variable {D O C : Type} [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup C] {incl : OrderEmbedding O D} {m : ℕ}
    {B : PicardAction incl (Fin 3 ⊕ Fin m) C} {R : EllipticRows B}
    {d : AbelianInvariants k} [IsAlgClosed k]
namespace RowData
variable (G : RowData R d) {L : Type} [AddCommGroup L]
    (S : PicardSystem (G.V.E ⨯ G.V.E).left L)
open FirstPull PointRestriction CurveSquare

theorem axis_class : S.pullClass G.P (xAxis G.V.E).left (G.yClass S) = 0 := by
  have eq : (xAxis G.V.E).left ≫ (prod.snd : G.V.E ⨯ G.V.E ⟶ G.V.E).left =
      (1 : G.V.E ⟶ G.V.E).left :=
    congrArg Over.Hom.left (prod.lift_snd (𝟙 G.V.E) (1 : G.V.E ⟶ G.V.E))
  rw [yClass,← G.P.pull_comp S G.P,eq,G.P.at_one]

def axisIso :
    (Scheme.Modules.pullback (xAxis G.V.E).left).obj (S.rep (G.yClass S)) ≅ G.P.rep 0 :=
  ((S.pull_iff G.P _ _ _).mp (G.axis_class S)).some

abbrev divisorComparison :=
  functions (G.V.E ⨯ G.V.E).left ≅ kernel (alongSection (G.axisIso S))

def surfaceDivisor (u : G.divisorComparison S) : DivisorSequence S G.surfaceRat (G.yClass S) :=
  DivisorSequence.ofRestriction S G.P G.surfaceRat OddCohomology.identity_rat
    (congrArg Over.Hom.left (xAxis_origin G.V.E)) (G.axisIso S)
    G.P.unit_section.choose_spec u

end RowData
end
end ACSP.Arithmetic.Dihedral
