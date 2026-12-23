import ACSP.HamiltonGeometricCover
import ACSP.GeometricCubic

/-! # The geometric inputs for A after proving the theta test -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
open OddCohomology
noncomputable section
open scoped Classical

/-- The projective group curve with its usual affine chart, its powers,
the principal polarization at the origin and the index and degree laws. -/
structure CubicData (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Prop where
  cubic : cubicGeometry k
  quotients : affineQuotients k
  picard : picardVarieties k
  dual : Polarization.HasDual k

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] [Algebra (ZMod 2) k]
    [Algebra.IsAlgebraic (ZMod 2) k]
set_option maxHeartbeats 4800000

theorem cubic_of_geometry (geom : geometricCubic k) : cubicGeometry k := by
  obtain ⟨E,g,pr,geom,u,j,op,over,pts,rank,laws⟩ := geom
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

