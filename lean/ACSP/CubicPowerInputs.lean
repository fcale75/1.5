import ACSP.HamiltonGeometric

/-! # Geometric inputs on powers of the cubic in characteristic two

These statements concern just an elliptic curve over k. No number
field, Hermitian lattice, local subgroups or prescribed isogeny occurs.
The degree comparison is requested only in equal dimensions. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
open OddCohomology
noncomputable section
open scoped Classical
variable {k C : Type} [Field k] [CharP k 2] [AddCommGroup C]
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C}
set_option maxHeartbeats 3800000

def powerIndex (O : OriginClass u R) (w : Omega k) : Prop :=
  ∀ {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left] (p : J → (Y ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) Y p))
    (e : J ≃ I) (Z : Over (Spec (CommRingCat.of k))) [GrpObj Z] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left],
    ∃ V : EllipticIndex O w (fun i : I => axis p prod (e.symm i)) Z,
      ∀ (f : Y ⟶ Z) [IsMonHom f], IsFinite f.left → Etale f.left → Surjective f.left →
      ∀ {A : Type} [AddCommGroup A] (P : PicardSystem Z.left A) (S : PicardProducts Z),
        HasDualDegrees p prod e V P S

def integralPowers (E : Over (Spec (CommRingCat.of k))) [GrpObj E] : Prop :=
  ∀ (J : Type) [Fintype J], ∃ (Y : Over (Spec (CommRingCat.of k))) (_ : GrpObj Y)
    (_ : IsProper Y.hom) (_ : AlgebraicGeometry.IsIntegral Y.left)
    (p : J → (Y ⟶ E)) (_ : ∀ i, IsMonHom (p i)),
    Nonempty (IsLimit (Fan.mk (f := fun _ : J => E) Y p))

def projectiveQuotients (k : Type) [Field k] : Prop :=
  ∀ {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] [IsCommMonObj Y]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left] {V : Type} [AddCommGroup V]
    (v : Multiplicative V ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    (G : AddSubgroup V), (G : Set V).Finite →
    ∃ (Z : Over (Spec (CommRingCat.of k))) (_ : GrpObj Z) (_ : IsProper Z.hom)
      (_ : AlgebraicGeometry.IsIntegral Z.left)
      (π₀ : Y ⟶ Z) (_ : IsMonHom π₀), Function.Surjective (onPoints π₀) ∧
      pointKernel π₀ v = G ∧ translationQuotient π₀ v G ∧
      ∃ (Λ A₀ : Type) (_ : CommRing A₀) (_ : SetLike Λ A₀) (_ : AddSubgroupClass Λ A₀)
        (𝒜 : ℕ → Λ) (_ : GradedRing 𝒜) (j : Z.left ⟶ Proj 𝒜), IsClosedImmersion j

def picardVarieties (k : Type) [Field k] : Prop :=
  ∀ (Z : Over (Spec (CommRingCat.of k))) [GrpObj Z] [IsCommMonObj Z]
    [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left],
    ∃ (A : Type) (_ : AddCommGroup A) (_ : PicardSystem Z.left A), Nonempty (PicardProducts Z)

end
end ACSP.Inversion.ProjectivePair.Cech
