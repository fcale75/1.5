import ACSP.PELAdjointCharacters

/-! # Hodge types in the adjoint representation -/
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

theorem adjoint_weights {X : X₀} (h : X ∈ P₀) :
    ∃ A ∈ P₀, ∃ Y ∈ P₀, ∃ Z ∈ P₀, X = A + Y + Z ∧
      HasWeight d L A (fun _ => 1) ∧ HasWeight d L Y torusRatio ∧
        HasWeight d L Z (fun z => (torusRatio z)⁻¹) := by
  let j := (J₀).toLinearMap
  have sqJ : ∀ x, j (j x) = -x := structureOver_sq d L ℂ
  obtain ⟨A,ha,antiPart,hb,eq,comm,anti,t⟩ :=
    commute_parts j sqJ (P₀) (structure_bracket d L ℂ) h
  refine ⟨A,ha,eigPart j antiPart ι,eigPart_mem j (P₀) antiPart ι hb t,
    eigPart j antiPart (-ι),eigPart_mem j (P₀) antiPart (-ι) hb t,?_,fixed_weight d L A comm,?_,?_⟩
  · rw [add_assoc,eigPart_add,eq]
  · exact eigen_weight d L _ ι _ (eigPart_apply j sqJ antiPart anti ι Complex.I_mul_I) positive_ratio
  exact eigen_weight d L _ (-ι) _
    (eigPart_apply j sqJ antiPart anti (-ι) (by rw [neg_mul_neg,Complex.I_mul_I])) negative_ratio

end
end ACSP.Picard.Sim.PEL

