import ACSP.CubicPowerInputs

/-! # The geometric hypotheses over the algebraic closure of the field of two elements -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
open OddCohomology
noncomputable section
open scoped Classical

/-- The projective group curve with its usual affine chart, its powers,
the principal polarization at the origin and the index and degree laws. -/
def cubicGeometry (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Prop :=
  ∃ (E : Over (Spec (CommRingCat.of k))) (_ : GrpObj E) (_ : IsProper E.hom)
    (_ : AlgebraicGeometry.IsIntegral E.left)
    (u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (j : Spec (CommRingCat.of (Pole.R k)) ⟶ E.left) (_ : IsOpenImmersion j),
    j ≫ E.hom = Spec.map (CommRingCat.ofHom (Pole.scalar k)) ∧
    (∀ x y h, Spec.map (CommRingCat.ofHom (Pole.value h)) ≫ j =
      (u (.ofAdd (.some x y h))).left) ∧ integralPowers E ∧
    ∀ {C : Type} [AddCommGroup C] (R : PicardSystem E.left C) (T : PicardProducts E)
      (O : OriginClass u R), curveCharts u R.rep O.base →
      closedDual u (originEmbedding O T) T R.rep ∧ ∀ w : Omega k, powerIndex O w

structure CubicTheorems (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Prop where
  cubic : cubicGeometry k
  quotients : projectiveQuotients k
  picard : picardVarieties k
  theta : thetaDuality k

end
end ACSP.Inversion.ProjectivePair.Cech
