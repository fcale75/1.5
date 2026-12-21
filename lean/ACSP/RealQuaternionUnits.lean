import ACSP.RealUnitVectors
import ACSP.VaryingLevel

/-! # The norm-one group of a definite real quaternion algebra -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian TwoCharts Module Topology
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    [FiniteDimensional ℝ D] [ContinuousStar D] (B : QuaternionModel ℝ D)
    (ha : B.a < 0) (hb : B.b < 0)

def unitLevel : {a : D // star a * a = 1} ≃ₜ (normForm B ha hb).level := by
  have : Nontrivial D := B.equiv.surjective.nontrivial
  have eq : (fun a : D => star a * a = 1) = (fun a => (normForm B ha hb).q a = 1) := by
    funext a
    apply propext
    change star a * a = 1 ↔ norm B a = 1
    conv_rhs => rw [← (algebraMap ℝ D).injective.eq_iff,norm_scalar,map_one,(B.comm a).eq]
  exact Homeomorph.setCongr (show {a : D | star a * a = 1} = {a | (normForm B ha hb).q a = 1}
    from congrArg (fun f => {a | f a}) eq)

include ha hb in
theorem unit_compact : CompactSpace {a : D // star a * a = 1} := by
  have : ProperSpace D := FiniteDimensional.proper ℝ D
  have : CompactSpace (Metric.sphere (0 : D) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact ((unitLevel B ha hb).trans
    ((normForm B ha hb).radial (ContinuousLinearEquiv.refl ℝ D))).symm.compactSpace

include ha hb in
theorem unit_simply : SimplyConnectedSpace {a : D // star a * a = 1} := by
  have := units_simply B ha hb
  exact (unitLevel B ha hb).toHomotopyEquiv.simplyConnectedSpace

end
end ACSP.Arithmetic.RealIsometries
