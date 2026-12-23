import ACSP.StabilizerTwist
import ACSP.ThetaDuality

/-! # Perfection of the theta pairing in coordinates

Shin, Abelian varieties and Weil representations, §2.2, Lemma 2.8.
Take the two universal points of the finite translation stabilizer,
and arbitrary lifts to the line bundle. The ratio of their two
composites is a function on the square of the stabilizer. The induced
map from the coordinate ring of its Cartier dual is an isomorphism.
No cohomology group, cover, or representation occurs in this input.
-/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory MonObj TensorProduct Scheme.Modules
open ACSP.TwoLines.FiniteKernel ProjectivePair.Cech
open Algebra.TensorProduct (includeLeft includeRight)
noncomputable section

/-- The ratio of two composites on the bundle is the scalar pulled
back from the parameter scheme. -/
def scalarCommutator {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {W : Over (Spec (CommRingCat.of k))} (q : W ⟶ base k A) (M : W.left.Modules)
    (r s : W ⟶ W) (comm : r ≫ s = s ≫ r)
    (a : M ⟶ (pushforward r.left).obj M) (b : M ⟶ (pushforward s.left).obj M)
    (u : Aˣ) : Prop :=
  let eq : r.left ≫ s.left = s.left ≫ r.left := congrArg Over.Hom.left comm
  let ab := b ≫ (pushforward s.left).map a ≫ (combineImages s.left eq).hom.app M
  let ba := a ≫ (pushforward r.left).map b ≫ (combineImages r.left rfl).hom.app M
  let c := ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ q.left.appTop).hom u.val
  ∀ (U : W.left.Opens) (x : Γ(M,U)),
    ab.app U x = ba.app U
      (W.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op c • x)

set_option maxHeartbeats 3400000

def thetaPerfection (k : Type) [Field k] : Prop :=
  ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] (L : X.left.Modules),
    LocalFrameMap.locallyFreeOne L →
    ∀ (Y : Over (Spec (CommRingCat.of k))) [GrpObj Y] (φ : X ⟶ Y) [IsMonHom φ],
    stabilizesUpToTwist L φ → ∀ (D : KernelCoordinates φ) [IsLocalRing D.R],
    let A := D.R ⊗[k] D.R
    let z := (ThetaScheme.universal D).val
    ∀ (W : Over (Spec (CommRingCat.of k))) (p : W ⟶ X) (q : W ⟶ base k A),
      IsPullback p.left q.left X.hom (base k A).hom →
      ∀ (r s : W ⟶ W), r ≫ p = p * (q ≫ change includeLeft ≫ z) → r ≫ q = q →
        s ≫ p = p * (q ≫ change includeRight ≫ z) → s ≫ q = q →
        ∀ (comm : r ≫ s = s ≫ r),
          let M := (pullback p.left).obj L
          ∀ (a : M ⟶ (pushforward r.left).obj M) (b : M ⟶ (pushforward s.left).obj M),
            IsIso a → IsIso b → ∀ u : Aˣ, scalarCommutator q M r s comm a b u →
              Function.Bijective (Cartier.transposeMap u.val)

end
end ACSP.Inversion
