import ACSP.OddSliceProduct
import ACSP.ProductOnChart

/-! # External products on the initial bundle, tested on one chart -/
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

structure ChartProduct (B : BasisAtZero Y.hom N E) where
  frame : LocalFrameMap.FrameOn N (region E {w}) B.τ
  multiply : Z → (N ⟶ (Scheme.Modules.pushforward p.left).obj L)
  sections : Z →ₗ[k] term Y.hom ((Scheme.Modules.pushforward p.left).obj L) E {w}
  local_eq : ∀ y, onSections Y.hom (multiply y) _ B.τ = sections y
  chart : ProductOnChart B (S.sectionAt p split kill) value 1 sections

variable {S p split kill E value} {B : BasisAtZero Y.hom N E}
    (C : S.ChartProduct p split kill E value B)

def ChartProduct.row (x : P) : Z →ₗ[k] k :=
  (rowAtOrigin B (S.sectionAt p split kill x).eval).comp C.sections

omit [CharP k 2] in
theorem ChartProduct.normalize (line : locallyFreeOne L) (x : P) :
    ∃ b : kˣ, ∀ y, b.val * C.row x y = value x y := by
  have test (y : Z) : C.row x y = 0 ↔ value x y = 0 := by
    rw [row,LinearMap.comp_apply,
      (S.sectionAt p split kill x).test B (line_of_free line) C.frame,
      C.chart.support,one_smul,not_ne_iff]
  obtain ⟨b,hb⟩ := ACSP.Arithmetic.HamiltonSplit.equal_vanishing _ _ (fun y => (test y).symm)
  exact ⟨b, fun y => (hb y).symm⟩

variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

theorem ChartProduct.restrict (x : P) (z : firstCohomology Y.hom E N) (y : Z) :
    S.base D E x (product p D E ac (C.multiply y) z) = C.row x y • z := by
  rw [S.base_product p split kill,← firstMap_comp,firstMap_value B (line_of_free S.line),
    C.local_eq]
  rfl

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
