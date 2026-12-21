import ACSP.OddTwoRestrictions

/-! # The ambient Picard class detects the stabilizer on the first factor -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (p : X ⟶ Y) [IsMonHom p] (i : Y ⟶ X) [IsMonHom i] (split : i ≫ p = 𝟙 Y)
set_option maxHeartbeats 1200000

namespace Projection
local notation "K₀" => equalizer p (1 : X ⟶ Y)

variable {G : Type} [AddCommGroup G] (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (e : AddMonoid.End G) (kill : ∀ x : e.range, u (.ofAdd x.val) ≫ p = 1)
    (proj : ∀ z : G, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))

open ACSP.Arithmetic.HamiltonSplit LocalFrameMap
variable {L : X.left.Modules} {N : Y.left.Modules} {D₁ : LocalFunctions.FirstBundle k e.range}

variable [IsProper X.hom] [IsAlgClosed k] [AlgebraicGeometry.IsIntegral X.left]

variable {H : Type} [AddCommGroup H]
    (V : PicardValues L H)
    (classes : ∀ f g : X ⟶ X, Nonempty ((Scheme.Modules.pullback f.left).obj L ≅
      (Scheme.Modules.pullback g.left).obj L) → V.value f = V.value g)

include classes in
theorem stable_value (free : locallyFreeOne L)
    (reg : D₁.functions = kernelFunctions p i u e kill split proj)
    (same : D₁.functions.Same D₁.M (kernelFrames p i u e kill split proj free).coordinates)
    (S : SliceBundle u e.range.subtype i L N)
    (base : N ≅ (Scheme.Modules.pullback i.left).obj L)
    (x : e.range) (stable : D₁.functions.Same (LocalFunctions.move D₁.M x) D₁.M) :
    V.value (rightTranslate (u (.ofAdd x.val))) = V.value (𝟙 X) := by
  obtain ⟨a⟩ := stable_restriction p i split u e kill proj free reg same x stable
  exact V.two_restrictions classes _ (first p i split) (inclusion p) p i
    (by rw [first_inclusion,div_mul_cancel]) a (S.iso x ≪≫ base)

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
