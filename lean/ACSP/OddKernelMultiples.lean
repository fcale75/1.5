import ACSP.OddKernelPoints

/-! # Multiplication by n on a scheme kernel from its universal property -/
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


def multiplyKernel (n : ℕ) : K₀ ⟶ K₀ :=
  equalizer.lift ((inclusion p)^n) (by rw [pow_comp,inclusion_p,one_pow,comp_one])

theorem multiply_inc (n : ℕ) :
    multiplyKernel p n ≫ inclusion p = inclusion p ≫ (𝟙 X)^n := by
  rw [comp_pow,Category.comp_id]
  exact equalizer.lift_ι _ _

theorem lift_multiple (n : ℕ) (y : e.range) :
    (liftPoint p u e kill y).left ≫ (multiplyKernel p n).left =
      (liftPoint p u e kill (n • y)).left := by
  have eq : liftPoint p u e kill y ≫ multiplyKernel p n = liftPoint p u e kill (n • y) := by
    apply (cancel_mono (inclusion p)).mp
    rw [Category.assoc,multiply_inc,← Category.assoc,liftPoint_inc,liftPoint_inc,
      comp_pow,Category.comp_id,← map_pow,← ofAdd_nsmul]
    rfl
  exact congrArg (fun z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ K₀ => z.left) eq

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
