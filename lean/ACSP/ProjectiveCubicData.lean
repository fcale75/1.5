import ACSP.ProjectiveCubicIndex
import ACSP.ProjectiveThreeFactors
import ACSP.CubicData

namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
open OddCohomology
noncomputable section
open scoped Classical

/-- The projective group curve with its usual affine chart, its powers,
the principal polarization at the origin and the index and degree laws. -/
def polarizedCubic (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Prop :=
  ∃ (E : Over (Spec (CommRingCat.of k))) (_ : GrpObj E) (_ : IsProper E.hom)
    (_ : AlgebraicGeometry.IsIntegral E.left)
    (u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (j : Spec (CommRingCat.of (Pole.R k)) ⟶ E.left) (_ : IsOpenImmersion j),
    j ≫ E.hom = Spec.map (CommRingCat.ofHom (Pole.scalar k)) ∧
    (∀ x y h, Spec.map (CommRingCat.ofHom (Pole.value h)) ≫ j =
      (u (.ofAdd (.some x y h))).left) ∧ integralPowers E ∧
    ∀ {C : Type} [AddCommGroup C] (R : PicardSystem E.left C) (T : PicardProducts E)
      (O : OriginClass u R), curveCharts u R.rep O.base →
      closedDual u (originEmbedding O T) T R.rep ∧ ∀ w : Omega k, projectivePowerIndex O w

structure PolarizedData (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Prop where
  cubic : polarizedCubic k
  quotients : affineQuotients k
  picard : picardVarieties k
  dual : Polarization.HasDual k

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] [Algebra (ZMod 2) k]
    [Algebra.IsAlgebraic (ZMod 2) k]
set_option maxHeartbeats 4800000

open Polarization

theorem polarized_cubic (laws : RiemannRochInputs k)
    (model : weierstrassModel (invariants k)) (univ : poincareExistence k) :
    polarizedCubic k := by
  obtain ⟨E,g,pr,geom,u,j,op,dim,over,pts⟩ := model (HamiltonCurve.E k)
  have integ := GeometricallyIntegral.isIntegral_of_subsingleton E.hom
  let H := affineModel u j over pts
  refine ⟨E,g,pr,integ,u,j,op,over,pts,integral_powers E,?_⟩
  intro C _ R T O charts
  have pol := ACSP.OriginDivisor.principal O T H charts
  have idx : projectiveIndexLaws (E := E) (u := u) (R := R) O :=
    projective_cubic_index (E := E) (u := u) (R := R) O T laws univ dim pol charts
  have rank := curveEnd.rank_bound u H
  have realizes (s : Shift k) : O.realizes s.endomorphism := by
    obtain ⟨f,act⟩ := TateQuotient.CurveMap.generator u j over pts s
    exact ⟨f,TateQuotient.Divisor.fixes u R T charts s f act,act⟩
  exact ⟨(HasDual.principalClosed laws.dual).on_curve O T pol,
    fun w => idx.rational rank w (realizes w.left) (realizes w.right)⟩

end
end ACSP.Inversion.ProjectivePair.Cech
