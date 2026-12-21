import ACSP.OddProductGraph
import ACSP.OddChartSplit

/-! # The value of a section detects the zero map on a slice -/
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

include free in
omit [CharP k 2] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem zero_on_slice (x : P) (y : D₁.Y) :
    chain (slice_section u inc₁ i p split kill x) (C.multiply y) (alongSection (S.iso x)) = 0 ↔
      y.val x = 0 := by
  obtain ⟨b,hb⟩ := C.normalize free x
  have eq : y.val x = b.val * C.row x y := (hb y).symm
  rw [eq,mul_eq_zero,or_iff_right b.ne_zero]
  rw [← cancel_mono ((pushforwardId Y.left).hom.app N),Limits.zero_comp,chain]
  simp only [Category.assoc,combineImages,Iso.trans_hom,NatTrans.comp_app]
  change C.multiply y ≫ (S.sectionAt p split kill x).eval = 0 ↔ _
  have he : fiber B (onSections Y.hom (C.multiply y ≫ (S.sectionAt p split kill x).eval)
      _ B.τ) = C.row x y := by
    change rowAtOrigin B (S.sectionAt p split kill x).eval
      (onSections Y.hom (C.multiply y) _ B.τ) = _
    rw [C.local_eq]
    rfl
  constructor
  · intro h
    rw [← he,h]
    have z : onSections Y.hom (0 : N ⟶ N) _ B.τ = 0 := by
      change (0 : N ⟶ N).app _ B.τ = 0
      rw [Scheme.Modules.Hom.zero_app]
      rfl
    rw [z,map_zero]
  · intro h
    rw [line_fiber_scalar B (line_of_free S.line) (C.multiply y ≫ _),he,h,PointImage.scalar_zero]

end ChartProduct
end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
