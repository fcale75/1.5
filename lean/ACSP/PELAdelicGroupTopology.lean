import ACSP.PELGeometricSurface

/-! # The topology of the finite adelic PEL group before choosing a split prime -/
namespace ACSP.Picard.Sim.Away.Quadratic
open NumberField IsDedekindDomain Geometric Local Topology Filter
open scoped NumberField.AdeleRing TensorProduct Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "S" => 𝔸ᶠ[ℚ]
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] F
set_option maxHeartbeats 1500000

theorem tensor_topological_ring : IsTopologicalRing (T) := by
  let e := (naturalAdelicBase (F := F)).equiv
  have h : IsInducing e := naturalAdelicBase_inducing
  refine { continuous_add := ?_, continuous_mul := ?_, continuous_neg := ?_ }
  · apply h.continuous_iff.mpr
    simp only [Function.comp_def,map_add]
    exact (h.continuous.comp continuous_fst).add (h.continuous.comp continuous_snd)
  · apply h.continuous_iff.mpr
    simp only [Function.comp_def,map_mul]
    exact (h.continuous.comp continuous_fst).mul (h.continuous.comp continuous_snd)
  · apply h.continuous_iff.mpr
    simp only [Function.comp_def,map_neg]
    exact h.continuous.neg

variable (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (d : Fin 3 → Fˣ)
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

theorem adelic_group_topological : IsTopologicalGroup (groupOver (S) a d) := by
  let : IsTopologicalRing (𝔸ᶠ[ℚ] ⊗[ℚ] E) := tensor_topological_ring
  infer_instance

end
end ACSP.Picard.Sim.Away.Quadratic
