import ACSP.PELComplexBasis

/-! # The polarization relates the entries at conjugate embeddings -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
open NumberField Hermitian.QuaternionModel Inversion.Index Module
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))

variable (L : RealStructures a d)
local notation "CC" => ℂ ⊗[ℝ] ℂ
local notation "W" => ℂ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "X₀" => Module.End ℂ (ℂ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0))
local notation "J₀" => structureOver d L ℂ
local notation "P₀" => pelTangent (a := a) d ℂ
open scoped Classical
local notation "Emb" => (QuadraticAlgebra F a 0) →ₐ[ℚ] ℂ
local notation "Idx" => ((QuadraticAlgebra F a 0) →ₐ[ℚ] ℂ) × Fin 3
local notation "pol" => LinearMap.BilinForm.baseChange ℂ (pairing δ (diagonalForm a d))
local notation "coords" => vectorComponents (AlgHom.card ℚ (QuadraticAlgebra F a 0) ℂ)

theorem cmVector_left (z : Idx) (x : W) :
    pol (cmVector z) x = traceWeight d z * coords x (otherIndex z) := by
  rw [← localPair_baseChange d (AlgHom.card ℚ E ℂ),localPair,Finset.sum_eq_single z]
  · rw [cmVector_self,mul_one]
  · intro t _ ne
    rw [cmVector_other ne,mul_zero,zero_mul]
  simp

theorem cmVector_right (z : Idx) (x : W) :
    pol x (cmVector (otherIndex z)) = traceWeight d z * coords x z := by
  rw [← localPair_baseChange d (AlgHom.card ℚ E ℂ),localPair,Finset.sum_eq_single z]
  · rw [cmVector_self,mul_one]
  · intro t _ ne
    have h : otherIndex t ≠ otherIndex z := by
      intro e
      apply ne
      simpa only [otherIndex_twice] using congrArg otherIndex e
    rw [cmVector_other h,mul_zero]
  simp

theorem cmVector_cross {X : X₀} (h : X ∈ P₀) {u v : Idx} (ne : v ≠ u)
    (zero : coords (X (cmVector u)) v = 0) :
    coords (X (cmVector (otherIndex v))) (otherIndex u) = 0 := by
  obtain ⟨c,hx⟩ := h.2
  have eq := hx (cmVector u) (cmVector (otherIndex v))
  rw [cmVector_right,cmVector_left,cmVector_right,zero,cmVector_other ne,
    mul_zero,mul_zero,zero_add] at eq
  exact (mul_eq_zero.mp eq).resolve_left (traceWeight_ne d u)

theorem cmVector_maps_zero {X : X₀} {τ : Emb}
    (h : X ∈ P₀) (block : ∀ i j, coords (X (cmVector (τ,i))) (τ,j) = 0) (i : Fin 3) :
    X (cmVector (τ,i)) = 0 := by
  apply (coords).injective
  rw [map_zero]
  funext z
  obtain ⟨υ,j⟩ := z
  by_cases e : τ = υ
  · subst υ
    exact block i j
  exact cmVector_block d h e

end
end ACSP.Picard.Sim.PEL

