import ACSP.RelativeDualConstruction

/-! # Riemann–Roch with the map to the dual defined by translation -/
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

structure ClassicalCohomology (X : Over (Spec (CommRingCat.of k))) [GrpObj X]
    [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] : Prop where
  finite : lineFinite X
  polynomial : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    ample (P.rep h) → ∀ a : A, ∃ p : Polynomial ℝ, ∀ n : ℕ,
      p.eval (n:ℝ) = (coherentEuler X.hom (numericalDimension X) (P.rep (n • h + a)) : ℝ)
  index : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    ample (P.rep h) → ∀ a : A, ∀ p : Polynomial ℝ,
    (∀ n : ℕ, p.eval (n:ℝ) = (coherentEuler X.hom (numericalDimension X) (P.rep (n • h + a)) : ℝ)) →
    p.eval 0 ≠ 0 → ∀ i : ℕ, i ≠ positiveRoots p → Subsingleton (sheafCohomology (P.rep a) i)
  rr : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A)
    (S : PicardProducts X) (D : DualVariety P S) (a : A),
    coherentEuler X.hom (numericalDimension X) (P.rep a) ^ 2 =
      (degree (D.polar a).left : ℤ)

structure ClassicalInputs (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Prop where
  index : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left], ClassicalCohomology X
  cover : ∀ {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsIntegral Y.left] (f : X ⟶ Y), IsFinite f.left →
    Etale f.left → Surjective f.left → CoverLineBundles (invariants k) X Y f
  dual : HasDual k
  degrees : DualIsogenyDegrees k

theorem ClassicalCohomology.relative (coh : ClassicalCohomology X) (D : DualVariety P S)
    (h : A) (pr : (invariants k).principal (X := X) (P.rep h)) :
    Nonempty (PrincipalRR P h (invariants k).degree ((invariants k).dim X)) := by
  have norm (a : A) := D.normalize h pr rfl (D.polar a)
  choose g hom deg acts using norm
  refine ⟨⟨g,fun a x => ?_,fun a => ?_⟩⟩
  · exact (D.polar_eval a x).symm.trans (acts a x).symm
  · exact (coh.rr P S D a).trans (congrArg Nat.cast (deg a).symm)

theorem ClassicalInputs.inputs (laws : ClassicalInputs k) (univ : poincareExistence k) :
    Inputs k where
  index X _ _ _ := by
    have c := laws.index X
    refine ⟨c.finite,c.polynomial,c.index,?_⟩
    intro A _ P h pr
    have := PrimeProduct.commutes X 2
    obtain ⟨_,_,_,⟨S⟩⟩ := LineHom.picardGroupFunctor.varieties univ X
    obtain ⟨D⟩ := laws.dual P S
    exact c.relative D h pr
  cover := laws.cover
  dual P S := by
    obtain ⟨D⟩ := laws.dual P S
    exact D.abelianDual univ laws.dual laws.degrees

end
end ACSP.Polarization
