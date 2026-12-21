import ACSP.OddFirstFactor
import ACSP.LineRegularPull

/-! # Constructing the multiplication maps on the complementary factor -/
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


open ACSP.Arithmetic.HamiltonSplit Scheme.Modules

namespace FirstFactor
variable {u inc₁ i p} {D₁ : LocalFunctions.FirstBundle k P}
    (B : FirstFactor u inc₁ p L N D₁) [IsMonHom i]
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (b : BasisAtZero Y.hom N E)
    (atPt : b.point ≫ (E.affine w).fromSpec = identityPoint Y)

variable (S : SliceBundle u inc₁ i L N) [AlgebraicGeometry.IsIntegral Y.left]
    {split : i ≫ p = 𝟙 Y} {kill : ∀ x, u (.ofAdd (inc₁ x)) ≫ p = 1}

def chart (atPt : b.point ≫ (E.affine w).fromSpec = identityPoint Y)
    (split : i ≫ p = 𝟙 Y) (kill : ∀ x, u (.ofAdd (inc₁ x)) ≫ p = 1) :
    S.ChartProduct p split kill E (D₁.functions.value D₁.M) b where
  frame := b.frame S.line
  multiply y := B.tensor.multiply (B.sections y)
  sections := (B.tensor.localSections (Over.w p) (Over.w B.fst) _ b.τ).comp B.sections
  local_eq y := (B.tensor.localSections_apply (Over.w p) (Over.w B.fst) _ b.τ (B.sections y)).symm
  chart := {
    first := B.Z.left
    N := B.M
    line := B.line
    pt := B.pt
    sections := fun y => B.sections y
    evaluates := B.value
    f := B.fst.left
    coordinate := fun x => by
      rw [one_smul]
      exact B.coordinate (i := i) E b atPt x
    trivialize := (B.tensor.atFrame (inverseImage_frame p.left (b.frame S.line))).iso
    local_eq := fun y => by
      simp only [LinearMap.comp_apply,TensorPairing.localSections_apply]
      exact B.tensor.multiply_frame (B.sections y) (b.frame S.line) }

include atPt B in
omit [IsMonHom p] [AlgebraicGeometry.IsIntegral Y.left] in
theorem regular_slice : RegularAlong X.hom
    (fun x => (sliceAt u inc₁ i x).left b.basePoint) D₁.functions := by
  have eq : (fun x => (sliceAt u inc₁ i x).left b.basePoint) = fun x => B.inc.left (B.pt x) :=
    funext fun x => (slice_base E b atPt x).trans (B.points x).symm
  rw [eq]
  exact B.regular.comp (Over.w B.inc)

end FirstFactor
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
