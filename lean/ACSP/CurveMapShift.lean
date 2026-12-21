import ACSP.CurveMapExtend
import ACSP.CurveShiftRing
import ACSP.CubicWeierstrassLine

/-! # The two Hamilton generators on the elliptic group scheme -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve ProjectivePair
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap PicardSystem TopologicalSpace
noncomputable section
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    {U : Scheme.{0}}
    [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left]
set_option maxHeartbeats 2200000
namespace CurveMap
open CategoryTheory.Limits Divisor

variable (j : Spec (CommRingCat.of (Pole.R k)) ⟶ C.left) [IsOpenImmersion j]
    (over : j ≫ C.hom = Spec.map (CommRingCat.ofHom (Pole.scalar k)))
    (pts : ∀ x y h, Spec.map (CommRingCat.ofHom (Pole.value h)) ≫ j =
      (c (.ofAdd (.some x y h))).left)

include over pts in
theorem generator (u : Shift k) :
    ∃ f : C ⟶ C, ∀ x, c (.ofAdd x) ≫ f = c (.ofAdd (u.endomorphism x)) := by
  let R := CommRingCat.ofHom u.ringMap
  let g := Spec.map R ≫ j
  refine extend c j g u.endomorphism _ _ (pts 0 0 (finite_zero k)) ?_ ?_
  · have eq : CommRingCat.ofHom (Pole.scalar k) ≫ R = CommRingCat.ofHom (Pole.scalar k) := by
      ext b
      exact u.ring_scalar b
    unfold g
    rw [Category.assoc,over,← Spec.map_comp,eq]
  intro y x hx
  cases x with
  | zero =>
    have bad := (affineModel c j over pts).off
    exfalso
    apply bad
    change origin (Divisor.points c 0) ∈ (j ''ᵁ ⊤)
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact ⟨origin y,congrArg origin hx⟩
  | some a b h =>
    have e : y = Spec.map (CommRingCat.ofHom (Pole.value h)) :=
      (cancel_mono j).mp (hx.trans (pts a b h).symm)
    have comp : R ≫ CommRingCat.ofHom (Pole.value h) =
        CommRingCat.ofHom (Pole.value (u.on_curve h)) :=
      congrArg CommRingCat.ofHom (u.ring_point h)
    unfold g
    rw [e,← Category.assoc,← Spec.map_comp,comp]
    exact pts _ _ (u.on_curve h)

end CurveMap
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
