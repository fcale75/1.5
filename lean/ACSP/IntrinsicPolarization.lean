import ACSP.AbelianLineGeometry
import ACSP.OriginIndependentKernel
import ACSP.ProductTranslationTest
import ACSP.ExteriorAmple

/-! # The product of principal polarizations, with no polarization axioms -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {X P T U : Over (Spec (CommRingCat.of k))}

open Inversion.Index
open ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap

def predicates (k : Type) [Field k] : LinePredicates k where
  ample := ample
  principal {X} L := ample L ∧ trivialKernel X L

abbrev invariants (k : Type) [Field k] := (predicates k).invariants

/-- Only the cohomological results about line bundles are needed here. -/
structure Cohomology (X : Over (Spec (CommRingCat.of k))) [GrpObj X] : Prop where
  finite : lineFinite X
  polynomial : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    ample (P.rep h) → ∀ a : A, ∃ p : Polynomial ℝ, ∀ n : ℕ,
      p.eval (n:ℝ) = (coherentEuler X.hom ((invariants k).dim X) (P.rep (n • h + a)) : ℝ)
  index : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    ample (P.rep h) → ∀ a : A, ∀ p : Polynomial ℝ,
    (∀ n : ℕ, p.eval (n:ℝ) = (coherentEuler X.hom ((invariants k).dim X) (P.rep (n • h + a)) : ℝ)) →
    p.eval 0 ≠ 0 → ∀ i : ℕ, i ≠ positiveRoots p → Subsingleton (sheafCohomology (P.rep a) i)
  rr : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    (invariants k).principal (X := X) (P.rep h) → Nonempty (PrincipalRR P h (invariants k).degree ((invariants k).dim X))


structure Inputs (k : Type) [Field k] : Prop where
  index : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left], Cohomology X
  cover : ∀ {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsIntegral Y.left] (f : X ⟶ Y), IsFinite f.left →
    Etale f.left → Surjective f.left → CoverLineBundles (invariants k) X Y f
  dual : ∀ {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left] {A : Type} [AddCommGroup A]
    (P : PicardSystem Z.left A) (S : PicardProducts Z), Nonempty (AbelianDual (invariants k) P S)

variable [CharP k 2] [IsAlgClosed k]

theorem principal_iff [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A : Type} [AddCommGroup A] (R : PicardSystem X.left A) (a : A) :
    (invariants k).principal (X := X) (R.rep a) ↔
      ample (R.rep a) ∧ Inversion.translationKernel (R.rep a) (𝟙 X) :=
  and_congr_right' (independent R a)

theorem product [GrpObj X] [GrpObj P] [IsProper X.hom] [IsProper P.hom]
    [AlgebraicGeometry.IsIntegral P.left] {J : Type} [Fintype J] (p : J → (P ⟶ X))
    (lim : IsLimit (Fan.mk (f := fun _ : J => X) P p)) :
    ProductPolarization (invariants k) p where
  principal R Q a h := ⟨ample_exterior p lim R Q (fun _ => a) (fun _ => h.1),
    product_kernel p lim R Q a h.2⟩

theorem Inputs.geometry (h : Inputs k) : AbelianLineGeometry (invariants k) where
  products p _ lim := product p lim
  index X _ _ _ :=
    { finite := (h.index X).finite
      principal_ample := fun _ pr => pr.1
      powers := fun R a => ample_power R a
      polynomial := (h.index X).polynomial
      index := (h.index X).index
      rr := (h.index X).rr }
  cover := h.cover
  dual := h.dual

end
end ACSP.Polarization
