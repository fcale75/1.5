import ACSP.GlobalPELModule

/-! # An integral lattice for each completely split auxiliary prime -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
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
local notation "U" => Fin 3 → 𝓞 (QuadraticAlgebra F a 0)
variable (b : Fin 3 → QuadraticAlgebra F a 0)

def GlobalIntegralModel (split : SplitAt E t) : Prop :=
  (∀ (c : ℤ_[t]) (y : 𝓞 E), split.extendOrder (c ⊗ₜ[ℤ] y) =
    (c : ℚ_[t]) ⊗ₜ[ℚ] (algebraMap (𝓞 E) E y)) ∧
  Function.Injective split.extendOrder ∧
  (∀ x : D, x ∈ Set.range split.extendOrder ↔ IsIntegral ℤ_[t] x) ∧
  ∃ c : Fin 3 → E, Function.Injective (latticeMap c) ∧
    Submodule.span ℚ (Set.range (globalVector c)) = ⊤ ∧
    (∀ u v : U, ∃ z : ℤ, PEL.pairing δ (diagonalForm a d) (globalVector c u) (globalVector c v) = z) ∧
    (∀ x : M, x ∈ completedSpan c t ↔ ∀ y ∈ completedSpan c t,
        (PEL.pairing δ (diagonalForm a d)).baseChange k x y ∈ PadicInt.subring t)

theorem integral_model (split : SplitAt E t) (τ : (I) → E →+* k)
    (ex : ∀ i (x : F), τ i (algebraMap F E x) = i x) : GlobalIntegralModel d split := by
  let r := fun i => (τ i).toRatAlgHom
  have hs : Section r := fun i => AlgHom.ext (ex i)
  choose c int h using rational_scale d r hs split
  have nz := adapted_ne d r c split h
  refine ⟨split.extendOrder_tmul,split.extendOrder_injective,split.extendOrder_range,c,
    latticeMap_injective c nz,globalVector_span c nz,globalPairing_integral d c int,?_⟩
  intro x
  rw [completedSpan_eq d r c split h]
  exact goodBasis_selfDual d r split.count hs x


end
end ACSP.Picard.Sim.Geometric
