import ACSP.EllipticDegreeFormula
import ACSP.TheoremADegree

/-! # Geometric hypotheses for Theorem A after deriving the elliptic degree formula -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {k : Type} [Field k]

structure AbelianLineGeometry (D : AbelianInvariants k) : Prop where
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


variable [CharP k 2] [IsAlgClosed k]

theorem AbelianLineGeometry.laws {L : LinePredicates k}
    (geo : AbelianLineGeometry L.invariants)
    (origin : ACSP.Arithmetic.Dihedral.ellipticOrigin L.invariants)
    (univ : poincareExistence k) : LineBundleLaws L.invariants where
  curve E _ _ _ _ hd := by
    have : GeometricallyIntegral E.hom := CurveDegree.group_integral
    obtain ⟨A,ag,P,⟨S⟩⟩ := LineHom.picardGroupFunctor.varieties univ E
    obtain ⟨a,_,_,pr⟩ := origin E hd P
    obtain ⟨D⟩ := geo.dual P S
    exact CurveDegree.integer_degree P S a (CurveDegree.separates P S L D a pr)
      (geo.index E) pr hd
  products := geo.products
  index := geo.index
  cover := geo.cover
  dual := geo.dual

end
end ACSP.Inversion.ProjectivePair.Cech
