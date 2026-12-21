import ACSP.PELRealEquivariance

/-! # Realizing the rational ball action on the full polarized domain -/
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

open QuasiSplit
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
    (σ : F →+* ℝ) (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val)
    (ψ : QuadraticAlgebra F a 0 →+* ℂ)

include other in
theorem realizes_polarized (ex : extendsReal ψ σ) (hp : 0 < (ψ δ).im)
    {R : GL (Fin 3) ℂ} (basis : pullForm R (witt (1:ℂ)) = ψ.mapMatrix (diagonalForm a d)) :
    Realizes d (polarizedDomain ψ (conjugate_quadratic ha ψ) basis) := by
  classical
  let b := finBasis ℚ F
  obtain ⟨s,hs⟩ := (Inversion.Index.real_bijective b).surjective σ
  have lifts (j : Fin (finrank ℚ F)) :
      ∃ f : E →+* ℂ, extendsReal f (real b j) ∧ 0 < (f δ).im ∧ (j = s → f = ψ) := by
    by_cases h : j = s
    · subst j
      rw [hs]
      exact ⟨ψ,ex,hp,fun _ => rfl⟩
    obtain ⟨f,hf,p⟩ := positive_extension ha (real b j)
    exact ⟨f,hf,p,fun e => False.elim (h e)⟩
  choose φ ext pos special using lifts
  have definite (j) (ne : j ≠ s) : ∀ i, 0 < real b j (d i).val :=
    other _ (fun e => ne ((Inversion.Index.real_bijective b).injective (e.trans hs.symm)))
  have h := special s rfl
  subst ψ
  exact realizes_with_places ha d b φ ext pos s definite basis

end
end ACSP.Picard.Sim.PEL
