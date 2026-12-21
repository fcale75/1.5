import ACSP.CubicCharts
import ACSP.CurveChartSimple
import ACSP.CurveChartSymmetry

/-! # The symmetric line and a section with a single simple zero -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k P : Type} [Field k] [Zero P] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1800000

open scoped Classical
open HamiltonCurve


variable [CharP k 2] {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
  [JacobsonSpace X]
  (rat : ∀ x, c x ≫ p = 𝟙 _)
  (cover : ∀ z : X, IsClosed ({z} : Set X) → ∃ x, origin (c x) = z)

namespace OriginChart

def pointFrames (H : OriginChart p c L) (rat : ∀ x, c x ≫ p = 𝟙 _)
    (cover : ∀ z : X, IsClosed ({z} : Set X) → ∃ x, origin (c x) = z) :
    PointFrames p c L where
  rat := rat
  frame := H.chosen
  cover := cover
  free := by
    intro z
    have hz := PointFrames.covers (fun x => (H.chosen x).dom)
      (fun x => (H.chosen x).mem) cover (show z ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨x,hx⟩ := Opens.mem_iSup.mp hz
    exact ⟨_,hx,_,(H.chosen x).frame⟩

end OriginChart

namespace CubicCharts
variable (H : CubicCharts p c)

include H rat cover in
theorem divisor [AlgebraicGeometry.IsReduced X] :
    ∃ (L : X.Modules) (B : OriginChart p c L) (D : PointFrames p c L)
      (u : Sections p L ⊤), B.IsSection u ∧ D.ZeroLocus u ∧ D.DividesAtZero u := by
  obtain ⟨L,⟨B⟩⟩ := H.line cover
  let D := B.pointFrames rat cover
  obtain ⟨u,hu⟩ := B.exists_section D
  exact ⟨L,B,D,u,hu,B.zero_locus D hu,B.simple_zero D hu⟩

include H rat cover in
theorem symmetric_divisor [AlgebraicGeometry.IsIntegral X]
    (neg : X ⟶ X) (inv : ∀ z, c z ≫ neg = c (-z))
    (shift : Points k → (X ⟶ X)) (move : ∀ a z, c z ≫ shift a = c (z+a)) :
    ∃ (L : X.Modules) (B : OriginChart p c L) (D : PointFrames p c L)
      (u : Sections p L ⊤), B.IsSection u ∧ D.ZeroLocus u ∧ D.DividesAtZero u ∧
        Nonempty ((Scheme.Modules.pullback neg).obj L ≅ L) := by
  obtain ⟨L,B,D,u,h,z,d⟩ := divisor rat cover H
  exact ⟨L,B,D,u,h,z,d,B.symmetric D neg inv shift move⟩

end CubicCharts
end
end ACSP.Inversion.ProjectivePair.Cech
