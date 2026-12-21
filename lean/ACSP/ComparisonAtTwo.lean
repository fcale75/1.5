import ACSP.FilteredTwist
import ACSP.SplitObstruction

/-!
# Input at the chosen place above two

In the division case, assume nonzero monodromy and semistable
comparison for the characteristic-zero representation. The residual
trace identity is a consequence. In the split case the input is the
finite model itself, on which the geometric argument can be applied.
-/
namespace ACSP.TwoLines
open Matrix OddDivision
open scoped Matrix
noncomputable section
variable {K k W G : Type} [NormedField K] [IsUltrametricDist K] [Field k]
    [Group W] [Group G]

def Special (ρ : W →* GL (Fin 2) (order K)) : Prop :=
  ∃ (I J : Type) (_ : Finite I) (D : Filtered K I J) (c : W →* (order K)ˣ),
    D.N ≠ 0 ∧ (∀ g, 2 ∣ (c g).val - 1) ∧ Nonempty (Comparison ρ c D)

theorem Special.twist [CharZero K] {ρ : W →* GL (Fin 2) (order K)}
    (sp : Special ρ) : TwistedPair ρ := by
  obtain ⟨I,J,fin,D,c,nz,unit,⟨C⟩⟩ := sp
  exact C.twist nz unit

inductive ComparisonAtTwo (σ : order K →+* k) (ρ : G →* GL (Fin 2) (order K)) :
    ((G →* GL (Fin 2) k) → Prop) → Prop where
  | split {Y R Ω : Type} [Group Y] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [Field Ω] [Algebra R Ω] (τ : Y →* (Ω ≃ₐ[R] Ω)) (j : Y →* G)
      (model : HasModel τ j ((GeneralLinearGroup.map σ).comp ρ)) :
      ComparisonAtTwo σ ρ (HasModel τ j)
  | division {Y : Type} [Group Y] (j : Y →* G) (sp : Special (ρ.comp j)) :
      ComparisonAtTwo σ ρ (TraceZero j)

theorem ComparisonAtTwo.residual [CharP k 2] [CharZero K]
    {σ : order K →+* k} {ρ : G →* GL (Fin 2) (order K)}
    {M : (G →* GL (Fin 2) k) → Prop} (h : ComparisonAtTwo σ ρ M) :
    M ((GeneralLinearGroup.map σ).comp ρ) := by
  cases h with
  | split _ _ model => exact model
  | division j sp =>
    obtain ⟨α,c,unit,eq⟩ := sp.twist
    intro g
    exact trace_twist σ _ _ _ (unit g) (eq g).1 (eq g).2

end
end ACSP.TwoLines
