import ACSP.PicardCubeDifference
import ACSP.OddTorsionMotions

/-! # Applying the theorem of the cube to the identity and a constant map -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k G : Type} [Field k] [AddCommGroup G]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (j : OddIndex)
set_option maxHeartbeats 800000

variable {A : Type} [AddCommGroup A] [IsCommMonObj X]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

structure PicardValues (L : X.left.Modules) (A : Type) [AddCommGroup A] where
  value : (X ⟶ X) → A
  same : ∀ f g, value f = value g →
    Nonempty ((Scheme.Modules.pullback f.left).obj L ≅ (Scheme.Modules.pullback g.left).obj L)
  constant : ∀ x : pt ⟶ X, value (toBase X ≫ x) = 0
  cube : ∀ f g h, value (f*g*h) =
    value (f*g) + value (f*h) + value (g*h) - value f - value g - value h

namespace PicardValues
variable {L : X.left.Modules} (V : PicardValues L A)

theorem law : CubeLaw V.value where
  one := by simpa only [comp_one] using V.constant 1
  cube := V.cube

theorem translated (x : pt ⟶ X) (hx : x^(j.n^2) = 1) :
    V.value (rightTranslate x ≫ (𝟙 X)^j.n) = V.value ((𝟙 X)^j.n) := by
  rw [comp_pow,Category.comp_id,rightTranslate]
  apply V.law.translated_power
  · rw [← comp_pow,hx,comp_one]
  · rw [← comp_pow,V.constant]

include V in
theorem invariant : (motions u j).preserves (bundle L j) := by
  intro x
  let y := u (.ofAdd x.toAdd.val)
  have hx : y^(j.n^2) = 1 := by
    have kill : j.n^2 • x.toAdd.val = 0 := x.toAdd.property
    unfold y
    rw [← map_pow,← ofAdd_nsmul,kill,ofAdd_zero,map_one]
  obtain ⟨i⟩ := V.same _ _ (V.translated j y hx)
  exact ⟨transitionIso L (rfl : (rightTranslate y).left ≫ times X j =
    (rightTranslate y).left ≫ times X j) ≪≫ i⟩

end PicardValues

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
