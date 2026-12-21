import ACSP.OddChartProduct
import ACSP.CechLiftSplit
import ACSP.PointImageNormalize

/-! # Splitting restriction to the complementary factor with a single section -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 800000
variable (p : X ⟶ Y) [IsMonHom p] (split : i ≫ p = 𝟙 Y)
    (kill : ∀ x, u (.ofAdd (inc₁ x)) ≫ p = 1)

namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (ac : affineAcyclic L) [CharP k 2]

variable {Z : Type} [AddCommGroup Z] [Module k Z] (value : P → Z →ₗ[k] k)

variable {S p split kill E value} {B : BasisAtZero Y.hom N E}
    (C : S.ChartProduct p split kill E value B)
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
open Scheme.Modules BundleChain

include C in
omit [CharP k 2] in
theorem ChartProduct.split_at (line : locallyFreeOne L) (x : P)
    (y : Z) (hy : value x y ≠ 0) :
    ∃ a : N ⟶ (pushforward p.left).obj L,
      chain (slice_section u inc₁ i p split kill x) a (alongSection (S.iso x)) =
        (pushforwardId Y.left).inv.app N := by
  obtain ⟨b,hb⟩ := C.normalize line x
  have nz : C.row x y ≠ 0 := by
    intro hz
    exact hy ((hb y).symm.trans (by rw [hz,mul_zero]))
  have e : C.multiply y ≫ (S.sectionAt p split kill x).eval = scalarMap Y.hom N (C.row x y) := by
    rw [line_fiber_scalar B (line_of_free S.line) (C.multiply y ≫ _)]
    change scalarMap Y.hom N (rowAtOrigin B (S.sectionAt p split kill x).eval
      (onSections Y.hom (C.multiply y) _ B.τ)) = _
    rw [C.local_eq]
    rfl
  refine ⟨scalarMap Y.hom N (C.row x y)⁻¹ ≫ C.multiply y,?_⟩
  apply (cancel_mono ((pushforwardId Y.left).hom.app N)).mp
  rw [Iso.inv_hom_id_app,chain]
  simp only [Category.assoc,combineImages,Iso.trans_hom,NatTrans.comp_app]
  change scalarMap Y.hom N (C.row x y)⁻¹ ≫ C.multiply y ≫
    (S.sectionAt p split kill x).eval = 𝟙 _
  rw [e]
  exact PointImage.scalar_cancel Y.hom N _ _ (mul_inv_cancel₀ nz)

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
