import ACSP.CubicAffineCoordinates
import ACSP.CurveAbscissaInvariant

/-! # Regular functions in the coordinates of the affine cubic -/
namespace ACSP.Inversion.ProjectivePair.Cech.CubicAffine
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
open HamiltonCurve Filter
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)}
    {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
    (H : CubicAffine p c) (rat : ∀ P, c P ≫ p = 𝟙 _)
set_option maxHeartbeats 1900000

omit [CharP k 2] in
include rat in
theorem coordinates (w : Γ(X,H.A)) :
    ∃ r : Pole.R k, ∀ x y e,
      value (c (.some x y e)) (H.on x y e) w = Pole.value e r := by
  have gen : w ∈ Subring.closure (insert H.xCoord (insert H.yCoord
      (Set.range (scalars p H.A)))) := by rw [H.gen]; trivial
  induction gen using Subring.closure_induction with
  | mem a ha =>
    rcases ha with rfl|rfl|⟨z,rfl⟩
    · exact ⟨Pole.xx k,fun x y e => (H.point x y e).1.trans (Pole.value_x e).symm⟩
    · exact ⟨Pole.yy k,fun x y e => (H.point x y e).2.trans (Pole.value_y e).symm⟩
    exact ⟨Pole.scalar k z,fun x y e =>
      (RationalValue.constant _ (rat _) (H.on x y e) z).trans (Pole.value_scalar e z).symm⟩
  | zero => exact ⟨0,by intros; rw [map_zero,map_zero]⟩
  | one => exact ⟨1,by intros; rw [map_one,map_one]⟩
  | neg a _ ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨-r,by intros; rw [map_neg,map_neg,hr]⟩
  | add a b _ _ ih jh =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := jh
    exact ⟨r+s,by intros; rw [map_add,map_add,hr,hs]⟩
  | mul a b _ _ ih jh =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := jh
    exact ⟨r*s,by intros; rw [map_mul,map_mul,hr,hs]⟩

omit [CharP k 2] in
theorem affine_point (P : Points k) (mem : origin (c P) ∈ H.A) :
    Abscissa.den P = 1 ∧ value (c P) mem H.xCoord = Abscissa.num P := by
  cases P with
  | zero => exact (H.off mem).elim
  | some x y e => exact ⟨rfl,(H.point x y e).1⟩

end
end ACSP.Inversion.ProjectivePair.Cech.CubicAffine
