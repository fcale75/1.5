import ACSP.DiagonalDegreeLaw

/-! # Degrees and dimensions are computed from the schemes

Only ampleness and the predicate of giving a principal polarization are
parameters. Degrees are ranks of finite flat covers, extended by zero.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {k : Type} [Field k]

open ACSP.FiniteDegree

structure LinePredicates (k : Type) [Field k] where
  ample : ∀ {X : Over (Spec (CommRingCat.of k))}, X.left.Modules → Prop
  principal : ∀ {X : Over (Spec (CommRingCat.of k))}, X.left.Modules → Prop

def LinePredicates.invariants (L : LinePredicates k) : AbelianInvariants k where
  dim := numericalDimension
  degree f := degree f.left
  ample := L.ample
  principal := L.principal

variable [IsAlgClosed k] (L : LinePredicates k)

theorem LinePredicates.isogenies : IsogenyDegrees L.invariants where
  id X _ _ _ := by
    change degree (𝟙 X : X ⟶ X).left = 1
    rw [Over.id_left]
    exact degree_iso _
  comp {X Y Z} _ _ _ _ _ _ _ _ _ h h' f hf g hg := multiply h h' f g
  length X Y _ _ _ _ _ _ _ := by
    intro f hom ne
    obtain ⟨_,_,_,_⟩ := of_nonzero (f := f.left) ne
    have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    exact degree_length f

structure CoverLineBundles (D : AbelianInvariants k)
    (X Y : Over (Spec (CommRingCat.of k))) (f : X ⟶ Y) : Prop where
  ample : ∀ L : Y.left.Modules, locallyFreeOne L → ∀ M : X.left.Modules,
    Nonempty ((Scheme.Modules.pullback f.left).obj L ≅ M) →
    D.ample (X := X) M → D.ample (X := Y) L
  scale : ∀ L : Y.left.Modules, locallyFreeOne L →
    coherentEuler X.hom (D.dim X) ((Scheme.Modules.pullback f.left).obj L) =
      (D.degree f : ℤ) * coherentEuler Y.hom (D.dim Y) L

structure ProductPolarization (D : AbelianInvariants k)
    {J : Type} [Fintype J] {X P : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj P]
    (p : J → (P ⟶ X)) : Prop where
  principal : ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (R : PicardSystem X.left A) (Q : PicardSystem P.left B) (a : A),
    D.principal (X := X) (R.rep a) →
    D.principal (X := P) (Q.rep (∑ i, R.pullClass Q (p i).left a))

structure LineBundleLaws (D : AbelianInvariants k) : Prop where
  curve : ∀ (E : Over (Spec (CommRingCat.of k))) [GrpObj E] [IsCommMonObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left], D.dim E = 1 →
    ∀ n : ℤ, (D.degree ((𝟙 E)^n) : ℤ) = n^2
  products : ∀ {J : Type} [Fintype J] {X P : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj P] [IsProper X.hom] [IsProper P.hom]
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral P.left]
    (p : J → (P ⟶ X)) [∀ i, IsMonHom (p i)],
    IsLimit (Fan.mk (f := fun _ : J => X) P p) → ProductPolarization D p
  index : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left], AbelianIndexLaw D X
  cover : ∀ {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsIntegral Y.left] (f : X ⟶ Y), IsFinite f.left →
    Etale f.left → Surjective f.left → CoverLineBundles D X Y f
  dual : ∀ {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left] {A : Type} [AddCommGroup A]
    (P : PicardSystem Z.left A) (S : PicardProducts Z), Nonempty (AbelianDual D P S)

theorem LinePredicates.geometric (laws : LineBundleLaws L.invariants) :
    GeometricAbelianLaws L.invariants where
  degrees := L.isogenies
  curve := laws.curve
  products {J} _ {X P} _ _ _ _ _ _ p _ lim := by
    refine ⟨(laws.products p lim).principal,?_⟩
    intro g _ f _ h
    exact diagonal_degree p lim g f h
  index := laws.index
  cover {X Y} _ _ _ _ _ _ f fin et sur := by
    obtain ⟨ample,scale⟩ := laws.cover f fin et sur
    exact ⟨degree_pos f.left,ample,scale⟩
  dual := laws.dual

end
end ACSP.Inversion.ProjectivePair.Cech
