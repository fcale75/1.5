import ACSP.DihedralDivisorEvaluation

/-! # From the divisor sequence and ordinary restriction to the two matrices -/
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

def fromDivisor (law : AbelianLaws d) (basis : k ≃ₗ[k] functionsSpace G.V.E)
    (div : DivisorSequence S G.surfaceRat (G.yClass S))
    (onto : Function.Surjective (G.ordinaryRestriction S)) : G.SurfaceData S where
  basis := basis
  sec := div.sec
  onto := onto
  inj := div.injective
  gen := by
    have := CurveSquare.proper G.V.E
    have := CurveSquare.integral G.V.E
    apply div.spans
    apply S.eval_zero_of_not_injective
    let j := (coefficient (G.V.E ⨯ G.V.E).hom div.sec).comp
      ((twoPulls G.V.E).comp (basis.prodCongr basis).toLinearMap)
    have inj : Function.Injective j :=
      div.injective.comp (twoPulls_injective.comp (basis.prodCongr basis).injective)
    exact forget_not_injective j inj _ onto (G.ordinary_bound law) _

end RowData
end
end ACSP.Arithmetic.Dihedral
