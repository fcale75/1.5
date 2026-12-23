import ACSP.ProductGeometricIndex

/-! # Dual abelian varieties and their degrees

Use pullback to identify the dual of a map from a principally polarized
variety. This formulation applies to arbitrary principally polarized
sources and uses no description of the source as a product.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {k A : Type} [Field k] [AddCommGroup A]
    {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

structure AbelianDual (D : AbelianInvariants k) (P : PicardSystem Z.left A)
    (S : PicardProducts Z) where
  B : Over (Spec (CommRingCat.of k))
  [grp : GrpObj B]
  [proper : IsProper B.hom]
  [integral : AlgebraicGeometry.IsIntegral B.left]
  W : Type
  [groupW : AddCommGroup W]
  points : Multiplicative W ≃* (pt ⟶ B)
  incl : W →+ A
  inj : Function.Injective incl
  image : ∀ a, a ∈ incl.range ↔ ∀ x : pt ⟶ Z,
    P.pullClass P (rightTranslate x).left a = a
  closed : closedDual points incl S P.rep
  dimension : D.dim B = D.dim Z
  dual : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left] {C : Type} [AddCommGroup C]
    (Q : PicardSystem X.left C) (h : C), D.principal (X := X) (Q.rep h) →
    D.dim X = D.dim Z → ∀ f : X ⟶ Z, IsMonHom f →
    ∃ (g : B ⟶ X) (_ : IsMonHom g), D.degree g = D.degree f ∧
      ∀ w, P.pullClass Q f.left (incl w) =
        Q.pullClass Q (rightTranslate (points (.ofAdd w) ≫ g)).left h - h

/-- The standard degree laws for maps between abelian varieties of the
same dimension. Degree zero is allowed. -/
structure IsogenyDegrees (D : AbelianInvariants k) : Prop where
  id : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left], D.degree (𝟙 X) = 1
  comp : ∀ {X Y Z : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y] [GrpObj Z]
    [IsProper X.hom] [IsProper Y.hom] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    [AlgebraicGeometry.IsIntegral Z.left], D.dim X = D.dim Y → D.dim Y = D.dim Z →
    ∀ f : X ⟶ Y, IsMonHom f → ∀ g : Y ⟶ Z, IsMonHom g →
    D.degree (f ≫ g) = D.degree f * D.degree g
  length : ∀ (X Y : Over (Spec (CommRingCat.of k))) [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsIntegral Y.left], D.dim X = D.dim Y →
    degreeByKernel (fun f : X ⟶ Y => D.degree f)

end
end ACSP.Inversion.ProjectivePair.Cech
