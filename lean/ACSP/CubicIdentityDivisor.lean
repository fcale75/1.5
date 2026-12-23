import ACSP.SimpleZeroDivisor
import ACSP.TheoremACurveRank
import ACSP.CurveOrderRosati
import ACSP.DihedralOriginEuler

/-! # Identifying the line bundle of the chart construction with the origin divisor -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

open ACSP.Arithmetic.Dihedral
variable {k : Type} [Field k]

variable [CharP k 2] [IsAlgClosed k] {D : AbelianInvariants k}
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsProper E.hom]
    [AlgebraicGeometry.IsIntegral E.left] {A : Type} [AddCommGroup A]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left A} (O : OriginClass u R) (T : PicardProducts E)
attribute [local instance] PicardProducts.c PicardProducts.a

include T in
theorem chart_divisor (charts : curveCharts u R.rep O.base) :
    ∃ s : Γ(R.rep O.base,⊤),
      SectionDivisor.CutsOut (L := R.rep O.base) s (identityPoint E) := by
  have : JacobsonSpace E.left := LocallyOfFiniteType.jacobsonSpace E.hom
  have reps := R.representatives T.double T.triple (T.universal.faces R T.double T.triple) u
  obtain ⟨⟨B⟩,_⟩ := curve_frames u R.rep O.base reps
  let r := fun x : Points k => (u (.ofAdd x)).left
  have b : PointFrames E.hom r (R.rep ((1:ℕ) • O.base)) := B 1
  rw [one_smul] at b
  obtain ⟨s,hs⟩ := charts.exists_section b
  have cut := b.cuts_out (charts.zero_locus b hs) (charts.simple_zero b hs)
  have eq : r 0 = identityPoint E := by unfold r; rw [ofAdd_zero,map_one]; rfl
  rw [eq] at cut
  exact ⟨s,cut⟩

include T in
theorem principal_of_origin [GeometricallyIntegral E.hom]
    (law : AbelianLaws D) (pol : ellipticOrigin D)
    (one : D.dim E = 1) (charts : curveCharts u R.rep O.base) :
    D.principal (X := E) (R.rep O.base) := by
  have := SquareZero.comm_of_points u
  obtain ⟨s,cut⟩ := chart_divisor O T charts
  obtain ⟨a,t,h,pr⟩ := pol E one R
  have eq := SectionDivisor.same_divisor R (origin_not_dominant law one) cut h
  rw [eq]
  exact pr

end
end ACSP.Inversion.ProjectivePair.Cech
