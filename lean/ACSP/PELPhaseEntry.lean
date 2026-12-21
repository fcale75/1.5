import ACSP.PELWeightDirection

/-! # Coordinates adapted to the Hodge homomorphism -/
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

def HasPhase (z : Idx) (t : ℂ) : Prop := ∀ x, coords (J₀ x) z = t * coords x z

theorem HasPhase.conjugate_vector {z : Idx} {t : ℂ} (h : HasPhase d L z t) :
    J₀ (cmVector (otherIndex z)) = (-t) • cmVector (otherIndex z) := by
  apply (coords).injective
  funext u
  apply mul_left_cancel₀ (traceWeight_ne d (otherIndex u))
  have eq := structureOver_skew d L ℂ (cmVector (otherIndex u)) (cmVector (otherIndex z))
  rw [cmVector_right,h,mul_left_comm,← cmVector_right,cmVector_left,cmVector_left,otherIndex_twice] at eq
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  linear_combination eq

theorem vector_conjugate_phase {z : Idx} {t : ℂ} (h : J₀ (cmVector z) = t • cmVector z) :
    HasPhase d L (otherIndex z) (-t) := by
  intro x
  have e := structureOver_skew d L ℂ (cmVector z) x
  rw [h,map_smul,LinearMap.smul_apply,smul_eq_mul,cmVector_left,cmVector_left] at e
  apply mul_left_cancel₀ (traceWeight_ne d z)
  linear_combination e

def PhaseBlock (τ : Emb) (r : Fin 3 → ℝ) : Prop :=
  ∀ i, HasPhase d L (τ,i) (phase (r i))

theorem PhaseBlock.vector {τ : Emb} {r : Fin 3 → ℝ} (h : PhaseBlock d L τ r) (i : Fin 3) :
    J₀ (cmVector (τ,i)) = phase (r i) • cmVector (τ,i) := by
  have mem : (J₀).toLinearMap ∈ P₀ := by
    refine ⟨structureOver_commute d L ℂ,0,fun x y => ?_⟩
    change pol (J₀ x) y + pol x (J₀ y) = _
    rw [structureOver_skew,neg_add_cancel,zero_mul]
  apply (coords).injective
  funext u
  obtain ⟨υ,j⟩ := u
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  by_cases e : τ = υ
  · subst υ
    rw [h j]
    by_cases eq : i = j
    · rw [eq]
    rw [cmVector_other (show (τ,j) ≠ (τ,i) from fun he => eq (congrArg Prod.snd he.symm)),
      mul_zero,mul_zero]
  have van := cmVector_block d mem (u := (τ,i)) (v := (υ,j)) e
  rw [cmVector_other (show (υ,j) ≠ (τ,i) from fun he => e (congrArg Prod.fst he.symm)),mul_zero]
  exact van

end
end ACSP.Picard.Sim.PEL

