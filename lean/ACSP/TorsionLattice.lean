import ACSP.FiniteLatticeComparison
import ACSP.IntegralModelReduction

/-! # The local finite flat input for a characteristic-zero representation -/
namespace ACSP.TwoLines.LatticeAtTwo
open Matrix OddDivision Hecke
open scoped Matrix
noncomputable section
variable {G W R Ω : Type} [Group G] [TopologicalSpace G] [Group W] [TopologicalSpace W]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field Ω] [Algebra R Ω]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {ρ : G →* GL (Fin 2) (PadicAlgCl 2)}
local notation "L" => PadicAlgCl 2

/-- The input concerns only integral representations over finite extensions
whose scalar extension is isomorphic to the local representation. -/
def FiniteFlatLattices (τ : W →* (Ω ≃ₐ[R] Ω)) (π : W →* GL (Fin 2) L) : Prop :=
  ∀ (E : IntermediateField ℚ_[2] L) [FiniteDimensional ℚ_[2] E],
    ∀ T : W →* GL (Fin 2) (order E), (∀ i j, Continuous (fun g => (T g).val i j)) →
      (∃ b : GL (Fin 2) L, ∀ g,
        (order L).subtype.mapMatrix ((T g).val.map (orderMap E)) = (b⁻¹ * π g * b).val) →
      Nonempty (TorsionPoints τ T)

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem FiniteFlatLattices.torsion (M : Hecke.IntegralModel ρ) (j : W →* G)
    (h : FiniteFlatLattices τ (ρ.comp j)) : TwoTorsion τ (M.τ.comp j) := by
  intro E fin T ct eq
  apply h E T ct
  refine ⟨M.b,fun g => ?_⟩
  rw [eq]
  exact M.conj (j g)

end
end ACSP.TwoLines.LatticeAtTwo
