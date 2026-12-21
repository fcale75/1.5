import ACSP.OddKernelShift

/-! # The pointwise stabilizer preserves the restriction of the line bundle -/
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

theorem stable_restriction (free : locallyFreeOne L)
    (reg : D₁.functions = kernelFunctions p i u e kill split proj)
    (same : D₁.functions.Same D₁.M (kernelFrames p i u e kill split proj free).coordinates)
    (x : e.range) (stable : D₁.functions.Same (LocalFunctions.move D₁.M x) D₁.M) :
    Nonempty ((Scheme.Modules.pullback (inclusion p ≫ rightTranslate (u (.ofAdd x.val))).left).obj L ≅
      (Scheme.Modules.pullback (inclusion p).left).obj L) := by
  have := kernel_proper p i split
  have := kernel_reduced p i split
  have := LocallyOfFiniteType.jacobsonSpace (K₀).hom
  let B := kernelFrames p i u e kill split proj free
  have g : PointFrames.Germs (fun y => (liftPoint p u e kill y).left) D₁.functions := by
    rw [reg]
    exact kernel_germs p i split u e kill proj
  have a := (same.moved x).reverse.chain (stable.chain same)
  obtain ⟨h⟩ := (B.same_pull_iff B g (shift p i u e split x).left (fun y => y+x)
    (lift_shift p i split u e kill x)).mp a
  exact ⟨restrictShift p i u e split kill x L ≪≫ h⟩

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
