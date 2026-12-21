import ACSP.GroupSchemeOrigin
import ACSP.ExternalTensorLinear
import ACSP.OddProductComplete
import ACSP.LineAffineFrame

/-! # The product on a chart from the external tensor product -/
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

/-- A geometric first factor, the line bundle on it, and an identification
    of the full line bundle with the external tensor product. -/
structure FirstFactor (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (p : X ⟶ Y) (L : X.left.Modules) (N : Y.left.Modules)
    (D₁ : LocalFunctions.FirstBundle k P) where
  Z : Over (Spec (CommRingCat.of k))
  fst : X ⟶ Z
  inc : Z ⟶ X
  retract : inc ≫ fst = 𝟙 Z
  pt : P → Z.left
  points : ∀ x, inc.left (pt x) = origin (u (.ofAdd (inc₁ x))).left
  regular : RegularAlong Z.hom pt D₁.functions
  M : Z.left.Modules
  line : LineBundle M
  sections : D₁.Y →ₗ[k] Sections Z.hom M ⊤
  value : ∀ x y, GeneratesNear M (pt x) (sections y) ↔ y.val x ≠ 0
  tensor : TensorPairing ((pullback fst.left).obj M) ((pullback p.left).obj N) L

namespace FirstFactor
variable {u inc₁ i p} {D₁ : LocalFunctions.FirstBundle k P}
    (B : FirstFactor u inc₁ p L N D₁) [IsMonHom i]
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (b : BasisAtZero Y.hom N E)
    (atPt : b.point ≫ (E.affine w).fromSpec = identityPoint Y)

include atPt in
theorem slice_base (x : P) :
    (sliceAt u inc₁ i x).left b.basePoint = origin (u (.ofAdd (inc₁ x))).left := by
  have h : (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y) ≫ sliceAt u inc₁ i x =
      u (.ofAdd (inc₁ x)) := by
    rw [sliceAt,← Category.assoc,one_comp,translate_point,_root_.one_mul]
  rw [BasisAtZero.basePoint,atPt]
  exact congrArg (fun m : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X => origin m.left) h

include atPt in
omit [IsMonHom p] in
theorem coordinate (x : P) :
    B.fst.left ((sliceAt u inc₁ i x).left b.basePoint) = B.pt x := by
  rw [slice_base E b atPt,← B.points,← Scheme.Hom.comp_apply]
  have eq : B.inc.left ≫ B.fst.left = 𝟙 _ := congrArg (fun t => t.left) B.retract
  rw [eq]
  rfl

end FirstFactor
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
