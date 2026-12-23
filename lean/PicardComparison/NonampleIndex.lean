import AmpleTrace
import AmpleRoots
import TranslateIndex

/-! # Only nonample symmetric classes remain -/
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

structure NonampleIndex (X : Over (Spec (CommRingCat.of k))) [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] : Prop where
  index : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    ample (P.rep h) → P.pullClass P (inverseMap X) h = h → generated P h →
    ∀ a : A, P.pullClass P (inverseMap X) a = a → ¬ ample (P.rep a) → ∀ p : Polynomial ℝ,
    (∀ n : ℕ, p.eval (n:ℝ) = (chi P (n • h + a) : ℝ)) →
    p.eval 0 ≠ 0 → ∀ i : ℕ, i ≠ positiveRoots p → Subsingleton (sheafCohomology (P.rep a) i)


theorem NonampleIndex.pair (law : NonampleIndex X) (dg : dilation X)
    (dual : ∀ {B : Type} [AddCommGroup B] (Q : PicardSystem X.left B),
      ∃ T : PicardProducts X, Nonempty (DualVariety Q T)) : PairIndex X where
  index := by
    intro A _ Q h ah sh gh a sa p hp nz i ne
    by_cases am : ample (Q.rep a)
    · obtain ⟨T,⟨F⟩⟩ := dual Q
      have hom := index_homogeneous F (dg 3 (by decide)) h ah
      rw [ample_roots hom a h am gh p hp nz] at ne
      exact ample_trace (S := T) dg a am sa i ne
    exact law.index Q h ah sh gh a sa am p hp nz i ne

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.NonampleIndex.pair
