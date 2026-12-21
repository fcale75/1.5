import ACSP.PELMixedTerm

/-! # The three weights on deformations of the identity -/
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
open TrivSqZeroExt
local notation "KC" => MonoidHom.ker (pushGroup d (fstHom ℚ ℂ ℂ) a)

def TangentWeight (k : KC) (χ : (CC)ˣ → ℂ) : Prop :=
  ∀ z, tangentConjugate d (deligneHom d L ℂ z) k =
    tangentChange d (AlgHom.id ℚ ℂ) (χ z) k

theorem tangent_weight_of_matrix (k : KC) {χ : (CC)ˣ → ℂ}
    (h : HasWeight d L (differential d k).val χ) : TangentWeight d L k χ := by
  intro z
  apply differential_injective
  rw [differential_scale]
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (pelAction ℂ a d (deligneHom d L ℂ z)).2.surjective x
  rw [differential_conjugate]
  exact h z y

theorem tangent_weights (k : KC) :
    ∃ p r s : KC, k = p*r*s ∧ TangentWeight d L p (fun _ => 1) ∧
      TangentWeight d L r torusRatio ∧ TangentWeight d L s (fun z => (torusRatio z)⁻¹) := by
  obtain ⟨A,hA,Y,hY,Z,hZ,eq,one,plus,minus⟩ :=
    adjoint_weights d L (differential d k).property
  obtain ⟨p,hp⟩ := differential_surjective d (⟨A,hA⟩ : P₀)
  obtain ⟨r,hr⟩ := differential_surjective d (⟨Y,hY⟩ : P₀)
  obtain ⟨s,hs⟩ := differential_surjective d (⟨Z,hZ⟩ : P₀)
  refine ⟨p,r,s,?_,tangent_weight_of_matrix d L p ?_,tangent_weight_of_matrix d L r ?_,
    tangent_weight_of_matrix d L s ?_⟩
  · apply differential_injective
    rw [differential_mul,differential_mul,hp,hr,hs]
    exact Subtype.ext eq
  · rw [hp]; exact one
  · rw [hr]; exact plus
  rw [hs]; exact minus

end
end ACSP.Picard.Sim.PEL

