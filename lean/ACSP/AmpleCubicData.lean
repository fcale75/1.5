import ACSP.AmpleCubicIndex
import ACSP.ProjectiveCubicData

namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
open OddCohomology
noncomputable section
open scoped Classical

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] [Algebra (ZMod 2) k]
    [Algebra.IsAlgebraic (ZMod 2) k]
set_option maxHeartbeats 4800000

open Polarization

theorem ample_cubic_of_powers (E : Over (Spec (CommRingCat.of k))) [g : GrpObj E]
    [pr : IsProper E.hom] [geom : GeometricallyIntegral E.hom]
    (u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (j : Spec (CommRingCat.of (Pole.R k)) ⟶ E.left) [op : IsOpenImmersion j]
    (dim : (invariants k).dim E = 1)
    (over : j ≫ E.hom = Spec.map (CommRingCat.ofHom (Pole.scalar k)))
    (pts : ∀ x y h, Spec.map (CommRingCat.ofHom (Pole.value h)) ≫ j =
      (u (.ofAdd (.some x y h))).left)
    (laws : AmpleOnPowers E) (univ : poincareExistence k) : polarizedCubic k := by
  have integ := GeometricallyIntegral.isIntegral_of_subsingleton E.hom
  let H := affineModel u j over pts
  refine ⟨E,g,pr,integ,u,j,op,over,pts,integral_powers E,?_⟩
  intro C _ R T O charts
  have pol := ACSP.OriginDivisor.principal O T H charts
  have idx : projectiveIndexLaws (E := E) (u := u) (R := R) O :=
    ample_cubic_index_on_powers (E := E) (u := u) (R := R) O T laws univ dim pol charts
  have rank := curveEnd.rank_bound u H
  have realizes (s : Shift k) : O.realizes s.endomorphism := by
    obtain ⟨f,act⟩ := TateQuotient.CurveMap.generator u j over pts s
    exact ⟨f,TateQuotient.Divisor.fixes u R T charts s f act,act⟩
  exact ⟨(HasDual.principalClosed laws.curve.dual).on_curve O T pol,
    fun w => idx.rational rank w (realizes w.left) (realizes w.right)⟩

theorem ample_cubic (laws : AmpleInputs k)
    (model : weierstrassModel (invariants k)) (univ : poincareExistence k) :
    polarizedCubic k := by
  obtain ⟨E,g,pr,geom,u,j,op,dim,over,pts⟩ := model (HamiltonCurve.E k)
  exact ample_cubic_of_powers E u j dim over pts (laws.onPowers E) univ

end
end ACSP.Inversion.ProjectivePair.Cech
