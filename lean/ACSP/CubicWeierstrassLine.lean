import ACSP.CubicPicardClass
import ACSP.CubicOpenImmersion

/-! # The class used in CurveFactors from the ordinary Weierstrass model

Give just the affine embedding and its identification on finite points.
No local coordinates or transition functions at infinity are required. -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap
noncomputable section
open scoped Classical
variable {k : Type} [Field k] [CharP k 2]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
set_option maxHeartbeats 1500000

local notation "U" => Spec (CommRingCat.of (Pole.R k))

def affineModel (j : U ⟶ C.left) [IsOpenImmersion j]
    (over : j ≫ C.hom = Spec.map (CommRingCat.ofHom (Pole.scalar k)))
    (pts : ∀ x y h, Spec.map (CommRingCat.ofHom (Pole.value h)) ≫ j =
      (c (.ofAdd (.some x y h))).left) :
    CubicAffine C.hom (fun x => (c (.ofAdd x)).left) := by
  refine CubicAffine.ofImmersion j (Over.w (c (.ofAdd 0))) ?_ over pts
  intro x y e
  have eq : c (.ofAdd x) = c (.ofAdd y) := by ext1; exact e
  exact congrArg Multiplicative.toAdd (c.injective eq)

variable [IsAlgClosed k] [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left]
    {H : Type} [AddCommGroup H] (R : H → C.left.Modules)
    {invC : H →+ H} {δ : H → (Points k →+ H)}
    (reps : PicardRepresentatives c R invC δ)
    (all : ∀ L : C.left.Modules, locallyFreeOne L → ∃ a, Nonempty (L ≅ R a))

include all reps in
theorem weierstrass_line (j : U ⟶ C.left) [IsOpenImmersion j]
    (over : j ≫ C.hom = Spec.map (CommRingCat.ofHom (Pole.scalar k)))
    (pts : ∀ x y h, Spec.map (CommRingCat.ofHom (Pole.value h)) ≫ j =
      (c (.ofAdd (.some x y h))).left) :
    ∃ a : H, invC a = a ∧ Nonempty (curveCharts c R a) ∧
      ∃ D : Pole.CoordinateSections k (powers (C := C) R a),
      ∀ n, 0 < n → ∀ x s, D.val n x s = 0 ↔
        ¬ GeneratesNear (R (n • a)) (curvePoint c x) s :=
  origin_sections c R all reps (affineModel c j over pts)

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
