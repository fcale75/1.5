import ACSP.PELRootOperator

/-! # The permitted matrix entries for the positive weight -/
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

theorem rootOperator_weight {τ : Emb} {r : Fin 3 → ℝ} (h : PhaseBlock d L τ r)
    {i j : Fin 3} (hi : r i < 0) (hj : 0 < r j) :
    rootOperator d (τ,i) (τ,j) ∈ positiveTangent d L := by
  have src : HasPhase d L (τ,i) (-ι) := by simpa only [phase,ite_eq_left hi] using h i
  have tgt : J₀ (cmVector (τ,j)) = ι • cmVector (τ,j) := by
    simpa only [phase,ite_eq_right hj.not_gt] using PhaseBlock.vector d L h j
  have src' := HasPhase.conjugate_vector d L src
  rw [neg_neg] at src'
  have tgt' := vector_conjugate_phase d L tgt
  refine ⟨rootOperator_tangent d rfl,eigen_weight d L _ ι _ ?_ positive_ratio⟩
  intro x
  constructor
  · rw [rootOperator_apply,map_sub,map_smul,map_smul,tgt,src',smul_sub,
      smul_comm _ ι,smul_comm _ ι]
  rw [rootOperator_apply,rootOperator_apply,src x,tgt' x,smul_sub,smul_smul,smul_smul]
  rw [mul_left_comm (traceWeight d (τ,j) / traceWeight d (τ,i))]

theorem phase_entry {τ : Emb} {r : Fin 3 → ℝ} (h : PhaseBlock d L τ r)
    {X : X₀} (hx : X ∈ positiveTangent d L) {i j : Fin 3}
    (nz : coords (X (cmVector (τ,i))) (τ,j) ≠ 0) : r i < 0 ∧ ¬ r j < 0 := by
  obtain ⟨a₁,a₂⟩ := positive_direction d L hx.2 (cmVector (τ,i))
  have ne : ι ≠ -ι := by intro e; have absurd := congrArg Complex.im e; norm_num at absurd
  constructor
  · by_contra hn
    rw [PhaseBlock.vector d L h i,phase,ite_eq_right hn,map_smul] at a₂
    have eq := congrFun (congrArg (coords) a₂) (τ,j)
    rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at eq
    exact ne (mul_right_cancel₀ nz eq)
  intro hn
  have eq := congrFun (congrArg (coords) a₁) (τ,j)
  rw [h j,phase,ite_eq_left hn,map_smul,Pi.smul_apply,smul_eq_mul] at eq
  exact ne (mul_right_cancel₀ nz eq.symm)

end
end ACSP.Picard.Sim.PEL

