import ACSP.PicardCubeRigidity
import ACSP.PolarizedIndexCover

/-! # Picard representability supplies the cube identities for the index calculation -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index OddCohomology
noncomputable section
variable {k I Pic R G : Type} [Field k] [Fintype I] [DecidableEq I]
    [AddCommGroup Pic] [Ring R] [AddCommGroup G] {incl : Matrix I I ℤ →+* R}
    {T Z : Over (Spec (CommRingCat.of k))} [GrpObj T] {D : PowerRR incl Pic}
set_option maxHeartbeats 2500000

structure PicardProducts (T : Over (Spec (CommRingCat.of k))) where
  C : Type
  A : Type
  [c : AddCommGroup C]
  [a : AddCommGroup A]
  double : PicardSystem (T ⨯ T).left C
  triple : PicardSystem (T ⨯ T ⨯ T).left A
  universal : PicardSystem.Poincare T

attribute [local instance] PicardProducts.c PicardProducts.a
variable [CharP k 2] [IsAlgClosed k] [IsProper T.hom] [AlgebraicGeometry.IsIntegral T.left]
    (H : PicardProducts T)

def PicardProducts.values (P : PicardSystem T.left Pic) (x : Pic) :
    PicardValues (X := T) (P.rep x) Pic :=
  P.values H.double H.triple (H.universal.faces P H.double H.triple) x

variable {u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T)}
    {E : Pic → T.left.Modules} {invC : Pic →+ Pic} {δ : Pic → (G →+ Pic)}
    (reps : PicardRepresentatives u E invC δ)
    (onto : ∀ L : T.left.Modules, locallyFreeOne L → ∃ x, Nonempty (L ≅ E x))

def PicardRepresentatives.system (reps : PicardRepresentatives u E invC δ)
    (onto : ∀ L : T.left.Modules, locallyFreeOne L → ∃ x, Nonempty (L ≅ E x)) :
    PicardSystem T.left Pic := ⟨E,reps.line,onto,reps.faithful,reps.add⟩

theorem PicardProducts.realize (x : Pic) (g : T ⟶ T) :
    Nonempty ((Scheme.Modules.pullback g.left).obj (E x) ≅
      E ((H.values (reps.system onto) x).value g)) :=
  ⟨(reps.system onto).comparison (reps.system onto) g.left x⟩

structure RepresentedIndex (T Z : Over (Spec (CommRingCat.of k))) [GrpObj T]
    (D : PowerRR incl Pic) where
  B : Type
  [b : AddCommGroup B]
  power : PicardSystem T.left Pic
  quotient : PicardSystem Z.left B
  products : PicardProducts T
  symmetric : power.pullClass power (inverseMap T) D.principal = D.principal
  euler : CoherentIndex T Z D power quotient

attribute [local instance] RepresentedIndex.b

def RepresentedIndex.polarized (V : RepresentedIndex T Z D) : PolarizedIndex T Z D where
  B := V.B
  C := V.products.C
  A := V.products.A
  power := V.power
  quotient := V.quotient
  double := V.products.double
  triple := V.products.triple
  cube := V.products.universal.faces V.power V.products.double V.products.triple
  symmetric := V.symmetric
  euler := V.euler

end
end ACSP.Inversion.ProjectivePair.Cech
