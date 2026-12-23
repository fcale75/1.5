import ACSP.EulerAmpleBounds
import ACSP.EulerCoverCriterion

/-! # Euler characteristics on finite étale covers of principally polarized powers -/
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

structure PicardIndexInputs (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Prop where
  index : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left], ClassicalCohomology X
  dual : HasDual k

include D E in
theorem DualVariety.etale_scale [IsCommMonObj X]
    (cx : ClassicalCohomology X) (cy : ClassicalCohomology Y)
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a)
    (finite : ∀ n : ℕ, 0 < n → IsFinite ((𝟙 X)^n : X ⟶ X).left)
    (f : X ⟶ Y) [IsFinite f.left] [Etale f.left] [Surjective f.left]
    (b : B) : coherentEuler X.hom (numericalDimension X) (P.rep (Q.pullClass P f.left b)) =
      (degree f.left : ℤ) * coherentEuler Y.hom (numericalDimension Y) (Q.rep b) := by
  obtain ⟨h,m,pos,amp,pull⟩ := reverse_ample P Q S a pr.1 sym finite f
  exact D.scale_by_section_bounds E cx cy f a pr h amp m pos pull
    (Euler.ample_bounds P Q f cx.finite cy.finite h amp) b

theorem PicardIndexInputs.index_law (laws : PicardIndexInputs k) (univ : poincareExistence k)
    (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left] : AbelianIndexLaw (invariants k) X where
  finite := (laws.index X).finite
  principal_ample _ pr := pr.1
  powers R a := ample_power R a
  polynomial := (laws.index X).polynomial
  index := (laws.index X).index
  rr P h pr := by
    have := PrimeProduct.commutes X 2
    obtain ⟨_,_,_,⟨S⟩⟩ := LineHom.picardGroupFunctor.varieties univ X
    obtain ⟨D⟩ := laws.dual P S
    exact (laws.index X).relative D h pr

end
end ACSP.Polarization

