import ACSP.GlobalPELSpan

/-! # The free module over the maximal order and its rational span -/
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

def latticeMap : (U) →ₗ[𝓞 E] (Fin 3 → E) where
  toFun := globalVector b
  map_add' u v := funext fun j => by simp [globalVector,mul_add]
  map_smul' c u := funext fun j => by
    simp [globalVector,Algebra.smul_def,mul_left_comm]

theorem latticeMap_injective (h : ∀ j, b j ≠ 0) :
    Function.Injective (latticeMap b) := by
  intro u v e
  funext j
  exact (IsFractionRing.injective (𝓞 E) E) (mul_left_cancel₀ (h j) (congrFun e j))

theorem globalVector_span (h : ∀ j, b j ≠ 0) :
    Submodule.span ℚ (Set.range (globalVector b)) = ⊤ := by
  let L := Submodule.span ℚ (Set.range (globalVector b))
  have coordinate (j : Fin 3) (x : E) : Pi.single j x ∈ L := by
    let c := (integralBasis E).repr (x / b j)
    have eq : Pi.single j x =
        ∑ i, c i • globalVector b (Pi.single j (RingOfIntegers.basis E i)) := by
      funext l
      rw [Finset.sum_apply]
      by_cases e : l = j
      · subst l
        simp only [Pi.single_eq_same,Pi.smul_apply,globalVector,← integralBasis_apply,
          ← mul_smul_comm,← Finset.mul_sum]
        exact (congrArg (b j * ·) ((integralBasis E).sum_repr (x / b j))).trans
          (mul_div_cancel₀ _ (h j)) |>.symm
      simp [Pi.single_eq_of_ne,e,globalVector]
    rw [eq]
    exact L.sum_mem fun i _ => L.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)
  apply top_unique
  intro x _
  have e : ∑ j, Pi.single j (x j) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  exact e ▸ L.sum_mem (fun j _ => coordinate j (x j))

end
end ACSP.Picard.Sim.Geometric
