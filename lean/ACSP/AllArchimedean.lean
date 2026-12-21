import ACSP.ComplexWittBasis
import ACSP.ArchimedeanBounds
import ACSP.DefiniteEntryBound
import ACSP.RealEmbeddings

/-!
# All archimedean bounds for a Picard surface

The two complex embeddings above the distinguished real place give
the same norms. At every other place the Hermitian form is definite.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
open Sim QuasiSplit NumberField Hermitian.QuaternionModel Transport
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

variable {σ : F →+* ℝ} {d : Fin 3 → Fˣ}
    (ha : ∀ ν : F →+* ℝ, ν a < 0)
    {φ : QuadraticAlgebra F a 0 →+* ℂ} (u : extendsReal φ σ)
    {R : GL (Fin 3) ℂ} (b : pullForm R (witt (1:ℂ)) = φ.mapMatrix (diagonalForm a d))
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val)

include u other in
theorem all_bounds :
    MatrixBounds (diagonalForm a d) (domainAt φ (conjugate_quadratic ha φ) b).D := by
  intro K L k l
  have each (i j : Fin 3) (ψ : E →+* ℂ) :
      ∃ B : ℝ, ∀ g : GU (diagonalForm a d), g.val.1 = 1 → meets g K L →
        ‖ψ (g.val.2.val i j)‖ ≤ B := by
    obtain ⟨ν,v⟩ := restriction ψ
    by_cases e : ν = σ
    · subst ν
      obtain ⟨B,h⟩ := bound_at φ (conjugate_quadratic ha φ) b k l i j
      refine ⟨B,fun g h₁ m => ?_⟩
      rw [same_norm ha u v]
      exact h g h₁ m
    obtain ⟨B,h⟩ := definite_entry ψ (conjugate_quadratic ha ψ)
      (fun i => ν (d i).val) (other ν e) (form_at v d) i j
    exact ⟨B,fun g h₁ _ => h g h₁⟩
  choose B h using each
  obtain ⟨M,hM⟩ := (Set.finite_range (fun p : Fin 3 × Fin 3 × (E →+* ℂ) => B p.1 p.2.1 p.2.2)).bddAbove
  exact ⟨M,fun g one m i j ψ => (h i j ψ g one m).trans (hM ⟨(i,j,ψ),rfl⟩)⟩

end
end ACSP.Picard.NegativeLines
