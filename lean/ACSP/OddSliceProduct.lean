import ACSP.OddSliceBundle
import ACSP.CechFiberRestriction

/-! # The translated inclusions are sections of the projection -/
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

include split kill in
theorem slice_section (x : P) :
    (sliceAt u inc₁ i x).left ≫ p.left = 𝟙 Y.left := by
  have h : sliceAt u inc₁ i x ≫ p = 𝟙 Y := by
    rw [sliceAt,Category.assoc,translate_over p _ (kill x),split]
  exact congrArg (fun d : Y ⟶ Y => d.left) h

namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (ac : affineAcyclic L) [CharP k 2]

def sectionAt (x : P) : FiberInclusion p.left L N :=
  ⟨_,slice_section u inc₁ i p split kill x,S.iso x⟩

def product (a : N ⟶ (Scheme.Modules.pushforward p.left).obj L) :
    firstCohomology Y.hom E N →ₗ[k] firstCohomology X.hom D L :=
  pullFirstOver (Over.w p) E D ac a

include split kill in
theorem base_product (x : P) (a : N ⟶ (Scheme.Modules.pushforward p.left).obj L)
    (z : firstCohomology Y.hom E N) :
    S.base D E x (product p D E ac a z) =
      firstMap Y.hom E (a ≫ (S.sectionAt p split kill x).eval) z := by
  refine (pullFirstOver_comp E D E (Over.w p) (Over.w (sliceAt u inc₁ i x))
    (Category.id_comp Y.hom) (slice_section u inc₁ i p split kill x)
    ac S.affine a (alongSection (S.iso x)) z).trans ?_
  rw [pullFirstOver_identity,Category.assoc,Category.assoc]
  rfl

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
