import ACSP.SnapperIndexInputs
import ACSP.LineCohomologyFinite

/-! # Geometric inputs for Theorem A on varieties carrying an ample bundle -/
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

def HasAmple (Z : Over (Spec (CommRingCat.of k))) : Prop := ∃ L : Z.left.Modules, ample L

structure RRIndex (X : Over (Spec (CommRingCat.of k))) [GrpObj X]
    [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] : Prop where
  index : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    ample (P.rep h) → ∀ a : A, ∀ p : Polynomial ℝ,
    (∀ n : ℕ, p.eval (n:ℝ) = (coherentEuler X.hom (numericalDimension X) (P.rep (n • h + a)) : ℝ)) →
    p.eval 0 ≠ 0 → ∀ i : ℕ, i ≠ positiveRoots p → Subsingleton (sheafCohomology (P.rep a) i)
  rr : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A)
    (S : PicardProducts X) (D : DualVariety P S) (a : A),
    coherentEuler X.hom (numericalDimension X) (P.rep a) ^ 2 =
      (degree (D.polar a).left : ℤ)

structure RiemannRochInputs (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Prop where
  rr : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left], HasAmple X → RRIndex X
  dual : HasDual k

theorem RiemannRochInputs.index (laws : RiemannRochInputs k)
    (Z : Over (Spec (CommRingCat.of k))) [GrpObj Z] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left] (amp : HasAmple Z) : ClassicalCohomology Z := by
  have h := laws.rr Z amp
  obtain ⟨_,a⟩ := amp
  exact IndexCohomology.classical ⟨Finiteness.line_finite Z a,h.index,h.rr⟩

theorem RiemannRochInputs.index_law (laws : RiemannRochInputs k) (univ : poincareExistence k)
    (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left] (amp : HasAmple X) : AbelianIndexLaw (invariants k) X where
  finite := (laws.index X amp).finite
  principal_ample _ pr := pr.1
  powers R a := ample_power R a
  polynomial := (laws.index X amp).polynomial
  index := (laws.index X amp).index
  rr P h pr := by
    have := PrimeProduct.commutes X 2
    obtain ⟨_,_,_,⟨S⟩⟩ := LineHom.picardGroupFunctor.varieties univ X
    obtain ⟨D⟩ := laws.dual P S
    exact (laws.index X amp).relative D h pr

end
end ACSP.Polarization
