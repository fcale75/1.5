import ACSP.PolarPullbackDegree

/-! # The dual of a finite étale quotient has the same degree

Descend a multiple of the symmetric principal class. Some multiple of this
descent has pullback of nonzero Euler characteristic by polynomiality.
Compute its square both by Riemann–Roch and by scaling under the cover. -/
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
variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

open Inversion.Index

theorem DualVariety.etale_degree (cx : ClassicalCohomology X) (cy : ClassicalCohomology Y)
    (h : A) (pr : (invariants k).principal (X := X) (P.rep h))
    (sym : P.pullClass P (inverseMap X) h = h)
    (f : X ⟶ Y) [IsMonHom f] [IsFinite f.left] [Etale f.left] [Surjective f.left]
    (scale : ∀ b : B, coherentEuler X.hom (numericalDimension X)
      (P.rep (Q.pullClass P f.left b)) =
        (degree f.left : ℤ) * coherentEuler Y.hom (numericalDimension Y) (Q.rep b)) :
    degree (D.dual E f).left = degree f.left := by
  obtain ⟨b,ne⟩ := D.nonzero_pull Q cx h pr sym f
  have dim : numericalDimension X = numericalDimension Y := congrArg
    (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat) (finite_dimension f.left)
  exact scale_degree_cancel ne (scale b) (D.pull_square E cx cy dim f b)

end
end ACSP.Polarization
