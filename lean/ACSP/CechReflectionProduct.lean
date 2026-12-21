import ACSP.CechSliceDetection
import ACSP.CechFirstComposition

/-! # A reflection on a product commutes with multiplication by first-factor sections -/
namespace ACSP.Inversion.ProjectivePair.Cech.BundleChain
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {r : Z ⟶ Spec (CommRingCat.of k)}
    {L : X.Modules} {M : Y.Modules} {N : Z.Modules}
    {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
set_option maxHeartbeats 1000000

open LocalFrameMap
variable [AlgebraicGeometry.IsReduced X] [JacobsonSpace X]
    (line : locallyFreeOne L) (free : locallyFreeOne M)
    {I : Type} (d : I → (Y ⟶ X)) (i : ∀ t, (pullback (d t)).obj L ≅ M)
    (cover : ∀ x : X, IsClosed ({x} : Set X) → ∃ t y, d t y = x)

variable [CharP k 2] {a : X ⟶ X} {v : Y ⟶ Y} {π : X ⟶ Y}
    [AlgebraicGeometry.IsIntegral Y] [UniversallyClosed q]
    {z : Spec (CommRingCat.of k) ⟶ Y} (rat : z ≫ q = 𝟙 _)
    (ha : a ≫ a = 𝟙 X) (hv : v ≫ v = 𝟙 Y)
    (sq : ∀ t, d t ≫ a = v ≫ d t) (over : v ≫ q = q) (proj : a ≫ π = π ≫ v)
    (sec : ∀ t, d t ≫ π = 𝟙 Y)
    (α : L ⟶ (pushforward a).obj L) (j : (pullback v).obj M ≅ M)
    (ra : chain ha α α = (pushforwardId X).inv.app L)
    (rv : chain hv (alongSection j) (alongSection j) = (pushforwardId Y).inv.app M)
    (m : M ⟶ (pushforward π).obj L)

include i cover line free rat ha hv sq over sec ra rv in
theorem reflection_multiply : chain proj m α = chain rfl (alongSection j) m := by
  have u (t : I) : d t ≫ π ≫ v = v := by rw [← Category.assoc,sec,Category.id_comp]
  apply detect_slices line free d i cover u
  intro t
  apply section_square rat free (sq t) over proj (sec t) (u t)
  exact involution_square ha hv (sq t) over α _ ra rv (i t) rat free j rfl

variable {o : X} {w : Y} {s : X ⟶ X} {b : Y ⟶ Y}
    (D : Atlas X s o) (E : Atlas Y b w)
    (oa : a ≫ p = p) (oproj : π ≫ q = p) (ac : affineAcyclic L) (acM : affineAcyclic M)

include i cover line free rat ha hv sq proj sec ra rv in
theorem reflection_product (x : firstCohomology q E M) :
    pullFirstOver oa D D ac α (pullFirstOver oproj E D ac m x) =
      pullFirstOver oproj E D ac m (pullFirstOver over E E acM (alongSection j) x) := by
  have h : (π ≫ v) ≫ q = p := by rw [Category.assoc,over,oproj]
  rw [pullFirstOver_comp E D D oproj oa h proj,pullFirstOver_comp E E D over oproj h rfl]
  exact congrArg (fun l => pullFirstOver h E D ac l x)
    (reflection_multiply line free d i cover rat ha hv sq over proj sec α j ra rv m)

end
end ACSP.Inversion.ProjectivePair.Cech.BundleChain

