import ACSP.LinePointGlue

/-! # Functions regular at a point and coordinates in local frames -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointFrames
variable (B : PointFrames p r L)

def Compatible (F : LocalFunctions.Frame k P) : Prop :=
  ∀ x, ∃ W : X.Opens, origin (r x) ∈ W ∧ ∃ t : Γ(L,W), LocalFrameMap.FrameOn L W t ∧
    ∀ y (hy : origin (r y) ∈ W), (F x y).val * B.ev y hy t = 1

theorem frame_ne (x y : P) (hy : origin (r y) ∈ (B.frame x).dom) :
    B.ev y hy (B.frame x).t ≠ 0 :=
  (B.ev_ne y hy _).mpr ⟨_,le_rfl,hy,(B.frame x).frame⟩

open scoped Classical in
def coordinates : LocalFunctions.Frame k P := fun x y =>
  if hy : origin (r y) ∈ (B.frame x).dom then
    (Units.mk0 _ (B.frame_ne x y hy))⁻¹ else 1

theorem compatible_coordinates : B.Compatible B.coordinates := by
  intro x
  refine ⟨_,(B.frame x).mem,(B.frame x).t,(B.frame x).frame,fun y hy => ?_⟩
  unfold coordinates
  rw [dite_eq_left hy]
  exact Units.inv_mul _

variable [AddCommGroup P] {R : LocalFunctions k P} {F : LocalFunctions.Frame k P}

def Germs (r : P → (Spec (CommRingCat.of k) ⟶ X)) (R : LocalFunctions k P) : Prop :=
  ∀ x (f : P → k), f ∈ R.ring x ↔
    ∃ W : X.Opens, origin (r x) ∈ W ∧ ∃ a : Γ(X,W),
      ∀ y (hy : origin (r y) ∈ W), value (r y) hy a = f y

include B in
theorem regular (g : Germs r R) : RegularAlong p (fun x => origin (r x)) R := by
  intro x W hx a f h
  refine (g x f).mpr ⟨W,hx,a,fun y hy => ?_⟩
  have eq := (RationalValue.basic (r y) hy _).mp (h y hy)
  rwa [map_sub,RationalValue.constant (r y) (B.rat y),sub_eq_zero] at eq

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
