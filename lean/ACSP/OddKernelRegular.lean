import ACSP.OddKernelMultiples
import ACSP.OddKernelFunctions

/-! # Inversion and all multiplication maps preserve the regular functions on the kernel -/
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

open LocalFunctions
theorem regular_of_morphism (σ : e.range → e.range) (m : (K₀).left ⟶ (K₀).left)
    (hm : ∀ y, (liftPoint p u e kill y).left ≫ m = (liftPoint p u e kill (σ y)).left) :
    RegularMap (kernelFunctions p i u e kill split proj) (kernelFunctions p i u e kill split proj) σ := by
  intro x f hf
  have g := kernel_germs p i split u e kill proj
  exact (g x _).mpr (PointGerm.Regular.pull (r := fun y => (liftPoint p u e kill y).left)
    (x := x) (f := f) σ m hm ((g (σ x) _).mp hf))

theorem kernel_regular_nsmul (n : ℕ) :
    RegularMap (kernelFunctions p i u e kill split proj) (kernelFunctions p i u e kill split proj)
      (fun x => n • x) :=
  regular_of_morphism p i split u e kill proj _ (multiplyKernel p n).left (lift_multiple p u e kill n)

theorem kernel_regular_neg :
    RegularMap (kernelFunctions p i u e kill split proj) (kernelFunctions p i u e kill split proj)
      Neg.neg :=
  regular_of_morphism p i split u e kill proj _ (negation p i split).left (lift_neg p i split u e kill)

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
