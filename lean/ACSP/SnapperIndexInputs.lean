import ACSP.SnapperCohomologyBound
import ACSP.SnapperPolynomial
import ACSP.EulerCubic

/-! # Recovering the Euler polynomial from coherent finiteness -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

open Inversion.Index

omit [CharP k 2] in
theorem Snapper.bounded_of_finite (fin : lineFinite X) {L : X.left.Modules}
    (l : locallyFreeOne L) : Snapper.bounded X.hom (numericalDimension X) L := by
  refine ⟨fin L l,fun n hn => ?_⟩
  exact (forgetGroup X.hom L n).subsingleton_congr.mpr (Snapper.above_dimension (X := X) l n hn)

structure IndexCohomology (X : Over (Spec (CommRingCat.of k))) [GrpObj X]
    [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] : Prop where
  finite : lineFinite X
  index : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    ample (P.rep h) → ∀ a : A, ∀ p : Polynomial ℝ,
    (∀ n : ℕ, p.eval (n:ℝ) = (coherentEuler X.hom (numericalDimension X) (P.rep (n • h + a)) : ℝ)) →
    p.eval 0 ≠ 0 → ∀ i : ℕ, i ≠ positiveRoots p → Subsingleton (sheafCohomology (P.rep a) i)
  rr : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A)
    (S : PicardProducts X) (D : DualVariety P S) (a : A),
    coherentEuler X.hom (numericalDimension X) (P.rep a) ^ 2 =
      (degree (D.polar a).left : ℤ)

theorem IndexCohomology.classical (h : IndexCohomology X) : ClassicalCohomology X where
  finite := h.finite
  polynomial := by
    intro A ag P a amp b
    have := QuasiCompact.compactSpace_of_compactSpace X.hom
    exact Snapper.polynomial X.hom (numericalDimension X) P
      (fun x => Snapper.bounded_of_finite h.finite (P.line x)) a amp b
  index := h.index
  rr := h.rr

structure IndexInputs (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Prop where
  index : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left], IndexCohomology X
  dual : HasDual k

theorem IndexInputs.picard (h : IndexInputs k) : PicardIndexInputs k :=
  ⟨fun X _ _ _ => (h.index X).classical, h.dual⟩

end
end ACSP.Polarization
