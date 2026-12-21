import ACSP.OddChartProduct
import ACSP.LineDenseFrame
import ACSP.CechPullLinear

/-! # The one-chart multiplication induces a bilinear product in cohomology -/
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
    [AlgebraicGeometry.IsIntegral X.left] (line : locallyFreeOne L)
open Scheme.Modules
namespace ChartProduct

include split in
omit [GrpObj X] [GrpObj Y] [IsMonHom p] [AlgebraicGeometry.IsIntegral X.left] [CharP k 2] in
theorem nonempty (B : BasisAtZero Y.hom N E) :
    Nonempty (p.left ⁻¹ᵁ region E {w}) := by
  refine ⟨⟨i.left B.basePoint,?_⟩⟩
  change p.left (i.left B.basePoint) ∈ region E {w}
  have e : i.left ≫ p.left = 𝟙 Y.left := congrArg (fun f => f.left) split
  rw [← Scheme.Hom.comp_apply,e]
  exact B.inside

include line in
omit [CharP k 2] in
theorem multiply_add (x y : Z) :
    C.multiply (x+y) = C.multiply x + C.multiply y := by
  have := nonempty (split := split) B
  apply dense_frame line C.frame
  rw [Scheme.Modules.Hom.add_app]
  change onSections Y.hom (C.multiply (x+y)) _ B.τ =
    onSections Y.hom (C.multiply x) _ B.τ + onSections Y.hom (C.multiply y) _ B.τ
  rw [C.local_eq,C.local_eq,C.local_eq,map_add]

include line in
omit [CharP k 2] in
theorem multiply_smul (c : k) (x : Z) :
    C.multiply (c • x) = scalarMap Y.hom N c ≫ C.multiply x := by
  have := nonempty (split := split) B
  apply dense_frame line C.frame
  change onSections Y.hom (C.multiply (c • x)) _ B.τ =
    onSections Y.hom (C.multiply x) _ (c • B.τ)
  rw [C.local_eq,_root_.map_smul,_root_.map_smul,C.local_eq]

def bilinear (line : locallyFreeOne L) :
    firstCohomology Y.hom E N →ₗ[k] Z →ₗ[k] firstCohomology X.hom D L where
  toFun z :=
    { toFun := fun y => product p D E ac (C.multiply y) z
      map_add' := fun x y => by
        rw [C.multiply_add line]
        exact pullFirstOver_sum E D _ _ _ _ z
      map_smul' := fun c x => by
        rw [C.multiply_smul line]
        exact pullFirstOver_scalar E D _ _ _ c z }
  map_add' x z := LinearMap.ext fun y => map_add (product p D E ac (C.multiply y)) x z
  map_smul' c x := LinearMap.ext fun y => _root_.map_smul (product p D E ac (C.multiply y)) c x

end ChartProduct

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology

