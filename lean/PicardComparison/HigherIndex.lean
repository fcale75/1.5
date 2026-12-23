import NonampleIndex
import SectionIndex
import CurveIndex

/-! # Only positive cohomological degrees on powers of dimension at least two remain -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
open Filter Polynomial FiniteDegree OddCohomology
noncomputable section
set_option maxHeartbeats 2800000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A : Type} [AddCommGroup A] {P : PicardSystem X.left A} {S : PicardProducts X}
    (D : DualVariety P S)
attribute [local instance] PicardProducts.c PicardProducts.a DualVariety.grp
  DualVariety.proper DualVariety.integral DualVariety.groupW



open Inversion.Index

structure HigherIndex (X : Over (Spec (CommRingCat.of k))) [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] : Prop where
  index : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    ample (P.rep h) → P.pullClass P (inverseMap X) h = h → generated P h →
    ∀ a : A, P.pullClass P (inverseMap X) a = a → ¬ ample (P.rep a) → ∀ p : Polynomial ℝ,
    (∀ n : ℕ, p.eval (n:ℝ) = (chi P (n • h + a) : ℝ)) →
    p.eval 0 ≠ 0 → ∀ i : ℕ, 0 < i → i ≤ numericalDimension X →
      i ≠ positiveRoots p → Subsingleton (sheafCohomology (P.rep a) i)


theorem of_higher_index (law : 2 ≤ numericalDimension X → HigherIndex X) (dg : dilation X)
    (dual : ∀ {B : Type} [AddCommGroup B] (Q : PicardSystem X.left B),
      ∃ T : PicardProducts X, Nonempty (DualVariety Q T)) : NonampleIndex X where
  index := by
    intro A _ Q h ah sh gh a sa am p hp nz i ne
    obtain ⟨T,⟨F⟩⟩ := dual Q
    have hom := index_homogeneous F (dg 3 (by decide)) h ah
    by_cases z : i = 0
    · subst i
      exact index_zero (S := T) hom a h ah gh p hp ne
    by_cases big : numericalDimension X < i
    · exact above_dimension (X := X) (Q.line _) i big
    by_cases dim : 2 ≤ numericalDimension X
    · exact (law dim).index Q h ah sh gh a sa am p hp nz i (by omega) (by omega) ne
    have e := curve_index (S := T) (by omega) hom h a ah gh am p hp nz
    exact False.elim (ne (by omega))

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.of_higher_index
