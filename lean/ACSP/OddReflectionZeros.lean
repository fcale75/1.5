import ACSP.OddProductZero
import ACSP.CechNegatedRestriction
import ACSP.GroupSchemeOrigin

/-! # The zeros of a reflected section are the negatives of the original zeros -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 1600000
variable (p : X ⟶ Y) [IsMonHom p] (split : i ≫ p = 𝟙 Y)
    (kill : ∀ x, u (.ofAdd (inc₁ x)) ≫ p = 1)

namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (ac : affineAcyclic L) [CharP k 2]

open ACSP.Arithmetic.HamiltonSplit Scheme.Modules BundleChain
variable {S p split kill E} {B : BasisAtZero Y.hom N E}
    {D₁ : LocalFunctions.FirstBundle k P}
    (C : S.ChartProduct p split kill E (D₁.functions.value D₁.M) B)
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

variable [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (ex : identityPoint X (IsLocalRing.closedPoint k) = o)
    (ey : identityPoint Y (IsLocalRing.closedPoint k) = w)
    (free : locallyFreeOne L) (zero : ∀ j, Subsingleton Γ(bundle L j,⊤))
    (van : ∀ j, affineAcyclic (bundle L j))

namespace ChartProduct

variable {a : X.left ⟶ X.left} (proj : a ≫ p.left = p.left)
    (α : L ⟶ (pushforward a).obj L)

    (sq : ∀ x, (sliceAt u inc₁ i x).left ≫ a = (sliceAt u inc₁ i (-x)).left)
    (ha : a ≫ a = 𝟙 X.left)
    (ra : chain ha α α = (pushforwardId X.left).inv.app L)

include free sq in
omit [CharP k 2] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem zero_after (x : P) (y t : D₁.Y) (h : chain proj (C.multiply y) α = C.multiply t)
    (hy : y.val (-x) = 0) : t.val x = 0 := by
  rw [← C.zero_on_slice free,h.symm]
  exact vanishes_after (identityPoint_over Y) S.line proj α (C.multiply y) (sq x)
    (slice_section u inc₁ i p split kill x) (slice_section u inc₁ i p split kill (-x))
    (S.iso (-x)) (alongSection (S.iso x)) ((C.zero_on_slice free (-x) y).mpr hy)

include free sq ha ra in
omit [CharP k 2] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem negated_zeros (x : P) (y t : D₁.Y) (h : chain proj (C.multiply y) α = C.multiply t) :
    t.val x = 0 ↔ y.val (-x) = 0 := by
  refine ⟨fun ht => ?_,C.zero_after free proj α sq x y t h⟩
  have h' : chain proj (C.multiply t) α = C.multiply y := by
    rw [← h,lift_twice proj α _ ha ra]
  exact C.zero_after free proj α sq (-x) t y h' (by rwa [neg_neg])

end ChartProduct
end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
