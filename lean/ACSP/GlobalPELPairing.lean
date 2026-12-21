import ACSP.RationalPELCoordinates

/-! # An integral lattice in the original rational Hermitian space -/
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

def globalVector (u : U) : Fin 3 → E :=
  fun j => b j * algebraMap (𝓞 E) E (u j)

theorem globalPairing_integral (int : ∀ j, IsIntegral ℤ (scaledCoefficient d j (b j)))
    (u v : U) : ∃ z : ℤ,
      PEL.pairing δ (diagonalForm a d) (globalVector b u) (globalVector b v) = z := by
  rw [PEL.pairing_apply]
  suffices h : IsIntegral ℤ
      (δ * (globalVector b u ⬝ᵥ diagonalForm a d *ᵥ star (globalVector b v))) by
    obtain ⟨z,e⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) h)
    exact ⟨z,e.symm⟩
  rw [dotProduct,Finset.mul_sum]
  apply IsIntegral.sum
  intro j _
  have diag : (diagonalForm a d *ᵥ star (globalVector b v)) j =
      algebraMap F E (d j).val * star (globalVector b v j) := by
    simp [diagonalForm,gramMatrix,mulVec,dotProduct,diagonal_apply,apply_ite (algebraMap F E)]
  have hv : IsIntegral ℤ (star (algebraMap (𝓞 E) E (v j))) :=
    (RingOfIntegers.isIntegral_coe (v j)).map (starRingEnd E).toIntAlgHom
  rw [diag,show δ * (globalVector b u j * (algebraMap F E (d j).val *
      star (globalVector b v j))) = scaledCoefficient d j (b j) * algebraMap (𝓞 E) E (u j) *
        star (algebraMap (𝓞 E) E (v j)) by
          unfold globalVector scaledCoefficient
          rw [star_mul]
          ring]
  exact ((int j).mul (RingOfIntegers.isIntegral_coe _)).mul hv

def completedSpan (t : ℕ) [Fact t.Prime] : Submodule ℤ_[t] (ℚ_[t] ⊗[ℚ] (Fin 3 → E)) :=
  Submodule.span ℤ_[t] (Set.range (fun u : U => (1:ℚ_[t]) ⊗ₜ[ℚ] globalVector b u))

def Adapted : Prop := ∀ (j : Fin 3) (τ : T), ‖factorAt d s (τ,j) * τ (b j)‖ = 1

theorem adapted_ne (split : SplitAt E t) (h : Adapted d s b) (j : Fin 3) : b j ≠ 0 := by
  obtain ⟨τ⟩ := (Fintype.card_pos_iff.mp (by rw [split.count]; exact Module.finrank_pos) :
    Nonempty (T))
  intro e
  simpa [e] using h j τ

end
end ACSP.Picard.Sim.Geometric
