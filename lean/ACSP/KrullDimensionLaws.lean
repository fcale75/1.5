import ACSP.GroupPowerDimension
import ACSP.AbelianProductLaws

/-! # Remaining abelian variety inputs with Krull dimension

The product dimension and invariance under a finite surjection are theorems.
The comparison of an abelian variety with its dual remains part of duality.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {k : Type} [Field k]

def krullInvariants (D : AbelianInvariants k) : AbelianInvariants k :=
  { D with dim := fun X => ((Order.krullDim X.left).unbotD 0).toNat }

structure CoverInvariants (D : AbelianInvariants k)
    (X Y : Over (Spec (CommRingCat.of k))) (f : X ⟶ Y) : Prop where
  positive : 0 < D.degree f
  ample : ∀ L : Y.left.Modules, locallyFreeOne L → ∀ M : X.left.Modules,
    Nonempty ((Scheme.Modules.pullback f.left).obj L ≅ M) →
    D.ample (X := X) M → D.ample (X := Y) L
  scale : ∀ L : Y.left.Modules, locallyFreeOne L →
    coherentEuler X.hom (D.dim X) ((Scheme.Modules.pullback f.left).obj L) =
      (D.degree f : ℤ) * coherentEuler Y.hom (D.dim Y) L

structure ProductInvariants (D : AbelianInvariants k)
    {J : Type} [Fintype J] {X P : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj P]
    (p : J → (P ⟶ X)) : Prop where
  principal : ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (R : PicardSystem X.left A) (Q : PicardSystem P.left B) (a : A),
    D.principal (X := X) (R.rep a) →
    D.principal (X := P) (Q.rep (∑ i, R.pullClass Q (p i).left a))
  product : ∀ (g : J → (X ⟶ X)) [∀ i, IsMonHom (g i)] (f : P ⟶ P) [IsMonHom f],
    (∀ i, f ≫ p i = p i ≫ g i) → D.degree f = ∏ i, D.degree (g i)

structure GeometricAbelianLaws (D : AbelianInvariants k) : Prop where
  degrees : IsogenyDegrees D
  curve : ∀ (E : Over (Spec (CommRingCat.of k))) [GrpObj E] [IsCommMonObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left], D.dim E = 1 →
    ∀ n : ℤ, (D.degree ((𝟙 E)^n) : ℤ) = n^2
  products : ∀ {J : Type} [Fintype J] {X P : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj P] [IsProper X.hom] [IsProper P.hom]
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral P.left]
    (p : J → (P ⟶ X)) [∀ i, IsMonHom (p i)],
    IsLimit (Fan.mk (f := fun _ : J => X) P p) → ProductInvariants D p
  index : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left], AbelianIndexLaw D X
  cover : ∀ {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsIntegral Y.left] (f : X ⟶ Y), IsFinite f.left →
    Etale f.left → Surjective f.left → CoverInvariants D X Y f
  dual : ∀ {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left] {A : Type} [AddCommGroup A]
    (P : PicardSystem Z.left A) (S : PicardProducts Z), Nonempty (AbelianDual D P S)

theorem GeometricAbelianLaws.abelian [IsAlgClosed k] {D : AbelianInvariants k}
    (laws : GeometricAbelianLaws (krullInvariants D)) : AbelianLaws (krullInvariants D) where
  degrees := laws.degrees
  curve := laws.curve
  products {J} _ {X P} _ _ _ _ _ _ p _ lim := by
    obtain ⟨principal,product⟩ := laws.products p lim
    exact ⟨group_power_dimension X p lim,principal,product⟩
  index := laws.index
  cover {X Y} _ _ _ _ _ _ f fin et sur := by
    obtain ⟨pos,ample,scale⟩ := laws.cover f fin et sur
    refine ⟨?_,pos,ample,scale⟩
    exact congrArg (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat) (finite_dimension f.left)
  dual := laws.dual

end
end ACSP.Inversion.ProjectivePair.Cech
