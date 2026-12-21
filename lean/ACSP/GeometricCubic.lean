import ACSP.IntegralPowers
import ACSP.GeometricIndexLaws
import ACSP.CubicGeometry

/-! # The geometric hypotheses over the algebraic closure of the field of two elements -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
open OddCohomology
noncomputable section
open scoped Classical

/-- The projective group curve with its usual affine chart, its powers,
the principal polarization at the origin and the index and degree laws. -/
def geometricCubic (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Prop :=
  ∃ (E : Over (Spec (CommRingCat.of k))) (_ : GrpObj E) (_ : IsProper E.hom)
    (_ : GeometricallyIntegral E.hom)
    (u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (j : Spec (CommRingCat.of (Pole.R k)) ⟶ E.left) (_ : IsOpenImmersion j),
    j ≫ E.hom = Spec.map (CommRingCat.ofHom (Pole.scalar k)) ∧
    (∀ x y h, Spec.map (CommRingCat.ofHom (Pole.value h)) ≫ j =
      (u (.ofAdd (.some x y h))).left) ∧ Module.rank ℤ (curveEnd u) ≤ 4 ∧
    letI := GeometricallyIntegral.isIntegral_of_subsingleton E.hom
    ∀ {C : Type} [AddCommGroup C] (R : PicardSystem E.left C) (T : PicardProducts E)
      (O : OriginClass u R), curveCharts u R.rep O.base →
      closedDual u (originEmbedding O T) T R.rep ∧ geometricIndexLaws O

structure GeometricInputs (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Prop where
  cubic : geometricCubic k
  quotients : projectiveQuotients k
  picard : picardVarieties k
  theta : thetaDuality k

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] [Algebra (ZMod 2) k]
    [Algebra.IsAlgebraic (ZMod 2) k]
set_option maxHeartbeats 4800000

theorem GeometricInputs.cubicTheorems (h : GeometricInputs k) : CubicTheorems k := by
  refine ⟨?_,h.quotients,h.picard,h.theta⟩
  obtain ⟨E,g,pr,geom,u,j,op,over,pts,rank,laws⟩ := h.cubic
  have integ := GeometricallyIntegral.isIntegral_of_subsingleton E.hom
  refine ⟨E,g,pr,integ,u,j,op,over,pts,integral_powers E,?_⟩
  intro C _ R T O charts
  obtain ⟨dual,idx⟩ := laws R T O charts
  have realizes (s : Shift k) : O.realizes s.endomorphism := by
    obtain ⟨f,act⟩ := TateQuotient.CurveMap.generator u j over pts s
    exact ⟨f,TateQuotient.Divisor.fixes u R T charts s f act,act⟩
  exact ⟨dual,fun w => idx.rational rank w (realizes w.left) (realizes w.right)⟩

end
end ACSP.Inversion.ProjectivePair.Cech
