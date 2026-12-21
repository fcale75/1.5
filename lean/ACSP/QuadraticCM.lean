import ACSP.UnitaryRoots
import Mathlib.NumberTheory.NumberField.CMField

/-!
# The CM field of the unitary surfaces

The negative parameter rules out a real embedding. The ground
field is totally real and the extension has degree two.
-/
namespace ACSP.Picard
open NumberField QuadraticAlgebra
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

theorem quadratic_cm (ha : ∀ σ : F →+* ℝ, σ a < 0) : IsCMField E := by
  have : IsTotallyComplex E := by
    refine (isTotallyComplex_iff E).mpr fun v => InfinitePlace.isComplex_iff.mpr fun h => ?_
    let r := h.embedding
    have sq : r omega ^ 2 = r (algebraMap F E a) := by
      rw [← map_pow,pow_two,omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
    have neg : r (algebraMap F E a) < 0 := ha (r.comp (algebraMap F E))
    exact (not_lt_of_ge (sq_nonneg (r omega))) (sq.trans_lt neg)
  have : Algebra.IsQuadraticExtension F E := ⟨finrank_eq_two _ _⟩
  exact IsCMField.ofCMExtension F E

end
end ACSP.Picard
