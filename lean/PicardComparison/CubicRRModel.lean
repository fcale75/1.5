import CubicRR
import WeierstrassBridge
import ACSP.EffectiveCurveOrigin

/-! # Riemann–Roch on powers of the projective cubic y² + y = x³ -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
open Inversion HamiltonCurve ProjectivePair.Cech LocalFrameMap PicardSystem
open WeierstrassBridge
noncomputable section
open scoped Classical
attribute [local instance] PicardProducts.c PicardProducts.a
set_option maxHeartbeats 5500000

theorem cubic_riemann_roch (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] :
    RRonPowers (projectiveCurve (HamiltonCurve.E k)) := by
  let E := projectiveCurve (HamiltonCurve.E k)
  obtain ⟨g,pr,geom,u,j,op,dim,hbase,pts⟩ :=
    on_projectiveCurve (invariants k) (HamiltonCurve.E k)
  have := GeometricallyIntegral.isIntegral_of_subsingleton E.hom
  have := SquareZero.comm_of_points u
  obtain ⟨C,_,R,⟨T⟩⟩ := LineHom.picardGroupFunctor.varieties (poincare_proved k) E
  let H := affineModel u j hbase pts
  obtain ⟨O,⟨charts⟩⟩ := TateQuotient.Divisor.of_affine u R T H
  have pol := ACSP.OriginDivisor.principal O T H charts
  have reps := R.representatives T.double T.triple (T.universal.faces R T.double T.triple) u
  have symm : R.pullClass R (inverseMap E) O.base = O.base :=
    curve_symmetric u R.rep O.base reps charts
  obtain ⟨w⟩ := has_omega k
  obtain ⟨i,act⟩ := TateQuotient.CurveMap.generator u j hbase pts w.left
  exact rr_of_origin O pol charts symm (curveEnd.rank_bound u H) (integral_powers E)
    T dim (Snapper.two_square u w.left i act)

end
end ACSP.Polarization
#print axioms ACSP.Polarization.cubic_riemann_roch
