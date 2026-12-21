import ACSP.LineRatioImage
import ACSP.FirstBundleRatios
import ACSP.CechSliceDetection

/-! # Reading off a section on the first factor from its values on slices -/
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


variable (reg : RegularAlong X.hom
    (fun x => (sliceAt u inc₁ i x).left B.basePoint) D₁.functions)

include free reg in
omit [CharP k 2] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left] in
theorem recognize (s : term Y.hom ((pushforward p.left).obj L) E {w}) :
    ∃ y, ∀ x, rowAtOrigin B (S.sectionAt p split kill x).eval s = C.row x y := by
  let ev := fun x => rowAtOrigin B (S.sectionAt p split kill x).eval
  choose b hb using C.normalize free
  let f : P → k := fun x => (b x).val * ev x s
  have hy : f ∈ D₁.Y := by
    apply D₁.section_of_ratios
    intro x t ht
    have eq (y : P) : t.val y = (b y).val * ev y (C.sections t) := (hb y t).symm
    have nz : ev x (C.sections t) ≠ 0 := by
      intro h
      exact ht ((eq x).trans (by rw [h,mul_zero]))
    have hr := image_ratio (Over.w p) reg ev
      (fun y v => (S.sectionAt p split kill y).test B (line_of_free free) C.frame v)
      s (C.sections t) x nz
    convert hr using 1
    funext y
    rw [eq y]
    exact mul_div_mul_left _ _ (b y).ne_zero
  let y : D₁.Y := ⟨f,hy⟩
  refine ⟨y,fun x => ?_⟩
  exact mul_left_cancel₀ (b x).ne_zero (hb x y).symm

end ChartProduct
end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
