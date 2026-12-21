import ACSP.IntegralPELTower

/-! # The topology of the split factor at the auxiliary prime -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
variable {t : ℕ} [Fact t.Prime]
local notation "I" => F →ₐ[ℚ] ℚ_[t]
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] ℚ_[t]
local notation "J" => (QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]) × Fin 3
local notation "V" => ((QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]) × Fin 3) → ℚ_[t]
variable (d : Fin 3 → Fˣ)
open scoped Classical
variable (s : (F →ₐ[ℚ] ℚ_[t]) → (QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]))
local notation "k" => ℚ_[t]
local notation "D" => ℚ_[t] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "M" => ℚ_[t] ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local notation "N" => Fintype.card (T) = Module.finrank ℚ E

open Topology
scoped instance splitTensorTop (t : ℕ) [Fact t.Prime] (L : Type) [Field L] [NumberField L] :
    TopologicalSpace (ℚ_[t] ⊗[ℚ] L) := moduleTopology ℚ_[t] _
scoped instance splitTensorModule (t : ℕ) [Fact t.Prime] (L : Type) [Field L] [NumberField L] :
    IsModuleTopology ℚ_[t] (ℚ_[t] ⊗[ℚ] L) := ⟨rfl⟩

variable {X : Type} [TopologicalSpace X]
set_option maxHeartbeats 1300000
theorem continuous_split_tensor (count : N) (f : X → (D)) :
    Continuous f ↔ ∀ τ : T, Continuous (fun x => atEmbedding (K := k) (a := a) k count τ (f x)) := by
  let e := (evaluateOver (K := k) (a := a) k count).toLinearEquiv
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  let _ : ContinuousAdd (D) := ModuleTopology.continuousAdd k _
  let _ : ContinuousSMul k (D) := ModuleTopology.continuousSMul k _
  have hs : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  change Continuous f ↔ ∀ τ : T, Continuous (fun x => e (f x) τ)
  rw [← continuous_pi_iff (f := fun x => e (f x))]
  exact ⟨fun hf => he.comp hf,fun hf => by simpa [Function.comp_def] using hs.comp hf⟩

theorem continuous_split_matrix (count : N) (f : X → GL (Fin 3) (D)) :
    Continuous (fun x => (f x).val) ↔
    ∀ τ : T, Continuous (fun x => (blocks (K := k) (a := a) k count (f x) τ).val) := by
  constructor
  · exact fun h τ => continuous_matrix fun i j =>
      (continuous_split_tensor count (fun x => (f x).val i j)).mp (h.matrix_elem i j) τ
  exact fun h => continuous_matrix fun i j =>
    (continuous_split_tensor count (fun x => (f x).val i j)).mpr
      fun τ => (h τ).matrix_elem i j

end
end ACSP.Picard.Sim.Geometric

