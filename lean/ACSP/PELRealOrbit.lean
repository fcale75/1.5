import ACSP.PELTransitive
import ACSP.ComplexWittBasis

/-! # Transitivity for every ternary form of the required signatures -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
open NumberField Hermitian.QuaternionModel Inversion.Index Module
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local instance : TopologicalSpace (T) := moduleTopology ℝ (T)
local instance : IsModuleTopology ℝ (T) := ⟨rfl⟩
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))
open QuasiSplit
variable (σ : F →+* ℝ) (neg : σ (d 0).val < 0) (pos : ∀ i, i ≠ 0 → 0 < σ (d i).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val)

include ha neg pos other in
theorem real_isometry_orbit :
    Nonempty (RealStructures a d) ∧ ∀ L M : RealStructures a d,
      ∃ g : groupOver ℝ a d, (pelAction ℝ a d g).1 = 1 ∧ Conjugates d L M g := by
  classical
  let b := finBasis ℚ F
  obtain ⟨s,hs⟩ := (Inversion.Index.real_bijective b).surjective σ
  choose φ ext hp using fun j => positive_extension ha (real b j)
  have definite (j) (ne : j ≠ s) : ∀ i, 0 < real b j (d i).val :=
    other _ (fun e => ne ((Inversion.Index.real_bijective b).injective (e.trans hs.symm)))
  obtain ⟨R,hr⟩ := complex_basis (fun i => σ (d i).val) neg pos
  have basis : pullForm R (witt (1:ℂ)) = (φ s).mapMatrix (diagonalForm a d) := by
    rw [form_at (ext s),hs]
    exact hr
  exact ⟨⟨(toVariable d b φ ha ext hp s definite basis).symm (structureAt ⟨center,center_mem⟩)⟩,
    conjugate_with_places ha d b φ ext hp s definite basis⟩

end
end ACSP.Picard.Sim.PEL

