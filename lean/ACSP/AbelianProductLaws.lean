import ACSP.AbelianDualDegrees

/-! # The external laws of degrees, products, duality and coherent cohomology

The product law for degrees is the ordinary product of degrees of
endomorphisms. Its application to integral matrices is proved separately.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {k : Type} [Field k]

structure AbelianProductLaw (D : AbelianInvariants k)
    {J : Type} [Fintype J] {X P : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj P]
    (p : J → (P ⟶ X)) : Prop where
  dimension : D.dim P = Fintype.card J * D.dim X
  principal : ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (R : PicardSystem X.left A) (Q : PicardSystem P.left B) (a : A),
    D.principal (X := X) (R.rep a) →
    D.principal (X := P) (Q.rep (∑ i, R.pullClass Q (p i).left a))
  product : ∀ (g : J → (X ⟶ X)) [∀ i, IsMonHom (g i)] (f : P ⟶ P) [IsMonHom f],
    (∀ i, f ≫ p i = p i ≫ g i) → D.degree f = ∏ i, D.degree (g i)

structure AbelianLaws (D : AbelianInvariants k) : Prop where
  degrees : IsogenyDegrees D
  curve : ∀ (E : Over (Spec (CommRingCat.of k))) [GrpObj E] [IsCommMonObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left], D.dim E = 1 →
    ∀ n : ℤ, (D.degree ((𝟙 E)^n) : ℤ) = n^2
  products : ∀ {J : Type} [Fintype J] {X P : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj P] [IsProper X.hom] [IsProper P.hom]
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral P.left]
    (p : J → (P ⟶ X)) [∀ i, IsMonHom (p i)],
    IsLimit (Fan.mk (f := fun _ : J => X) P p) → AbelianProductLaw D p
  index : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left], AbelianIndexLaw D X
  cover : ∀ {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsIntegral Y.left] (f : X ⟶ Y), IsFinite f.left →
    Etale f.left → Surjective f.left → AbelianCoverLaw D X Y f
  dual : ∀ {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left] {A : Type} [AddCommGroup A]
    (P : PicardSystem Z.left A) (S : PicardProducts Z), Nonempty (AbelianDual D P S)

end
end ACSP.Inversion.ProjectivePair.Cech
