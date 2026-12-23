import ACSP.CartierInfinitesimal
import ACSP.ThetaGeometricApplication

/-! # Infinitesimal form of the theta input

For each translation stabilizer with local coordinate algebra R it is
enough to test the scalar of the commutator over R[ε]/(ε²). Compare
a tangent point with the origin against the universal second point. -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory MonObj TensorProduct Scheme.Modules
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace UniversalShift
open ACSP.TwoLines.FiniteKernel KernelCoordinates ThetaScheme
open Algebra.TensorProduct (includeLeft includeRight productMap)
noncomputable section
variable {k : Type} [Field k]
set_option maxHeartbeats 5400000

def thetaFirstOrder (k : Type) [Field k] : Prop :=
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
              ∀ x : D.R →ₐ[k] DualNumber k,
                Cartier.character u.val x =
                  Cartier.character u.val ((Algebra.ofId k (DualNumber k)).comp D.origin) →
                  x = (Algebra.ofId k (DualNumber k)).comp D.origin

theorem thetaPerfection.first_order (perfect : thetaPerfection k) : thetaFirstOrder k := by
  unfold thetaFirstOrder
  intro X _ _ _ _ L line Y _ φ _ stab D _ A z W p q pb r s rx rq sy sq comm M a b ha hb u hc x eq
  have sur := (perfect X L line Y φ stab D W p q pb r s rx rq sy sq comm a b ha hb u hc).2
  exact Cartier.distinctCharacters.injective u.val (Cartier.distinct_of_surjective sur) eq

theorem thetaFirstOrder.duality (perfect : thetaFirstOrder k) (P : PicardFunctor) :
    thetaDuality k := by
  intro _ C _ _ _ _ line Y _ φ _ ker D _ t e ratio
  have : IsProper C.overSpace.hom := inferInstanceAs (IsProper C.p)
  have : AlgebraicGeometry.IsIntegral C.overSpace.left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral C.X)
  let A := D.R ⊗[k] D.R
  let o := productMap D.origin D.origin
  let h := C.scalarAcyclic line A
  let x := change (includeLeft : D.R →ₐ[k] A) ≫ (universal D).val
  let y := change (includeRight : D.R →ₐ[k] A) ≫ (universal D).val
  let r := C.shift o h x
  let s := C.shift o h y
  have comm : r ≫ s = s ≫ r := by
    unfold r s
    rw [shift_mul,shift_mul,_root_.mul_comm x y]
  have hc := Map.ratio_on_sections (C.fromScalars o h) (first C D line t)
    (UniversalShift.second C D line t) comm e ratio
  have infinitesimal := (perfect C.overSpace C.L line Y φ (ker.twist line P) D
    (C.overAlgebra o h).overSpace (C.fromBase o h).underlying
    (C.fromScalars o h).projection (C.pullback_square o h)
    r s (C.shift_first o h x) (C.shift_second o h x)
    (C.shift_first o h y) (C.shift_second o h y) comm
    (first C D line t).lift (UniversalShift.second C D line t).lift
    (onSquare_iso C D line t includeLeft) (onSquare_iso C D line t includeRight) e hc)
  apply Cartier.distinct_of_first_order D.origin
  intro f df zero
  apply Cartier.variation_trivial D.origin f df.leibniz
  apply infinitesimal
  unfold Cartier.character
  rw [Cartier.variation_product,zero,map_zero,mul_zero,add_zero]
  congr 2

end
end ACSP.Inversion
