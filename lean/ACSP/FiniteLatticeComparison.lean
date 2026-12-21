import ACSP.CoefficientOrder
import ACSP.TwoTorsionCoordinates
import Mathlib.NumberTheory.Padics.Complex

/-! # The split comparison from two-torsion of a lattice over a finite extension -/
namespace ACSP.TwoLines.LatticeAtTwo
open Matrix Hecke OddDivision
open scoped Matrix
noncomputable section
variable {G W R Ω k : Type} [Group G] [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    [CompactSpace W] [T2Space W] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field Ω] [Algebra R Ω] [Field k] [CharP k 2]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {j : W →* G}
    {ρ : G →* GL (Fin 2) (order (PadicAlgCl 2))}
local notation "L" => PadicAlgCl 2

theorem finite_lattice {n : Type} [Fintype n] [DecidableEq n]
    (ψ : W →* GL n (order L)) (ct : ∀ i j, Continuous (fun g => (ψ g).val i j)) :
    ∃ E : IntermediateField ℚ_[2] L, FiniteDimensional ℚ_[2] E ∧
      ∃ T : W →* GL n (order E), (∀ i j, Continuous (fun g => (T g).val i j)) ∧
        ∀ g, (T g).val.map (orderMap E) = (ψ g).val := by
  have c (i j : n) : Continuous (fun g => ((ψ g).val i j).val) :=
    continuous_subtype_val.comp (ct i j)
  obtain ⟨E,fin,h⟩ := finite_coefficients ℚ_[2]
    ((GeneralLinearGroup.map (order L).subtype).comp ψ) c
  exact ⟨E,fin,overOrder ψ h,overOrder_cont ψ h ct,overOrder_eq ψ h⟩

/-- Local input on each finite field of definition of the given integral
matrices. No quotient of a finite flat group is required. -/
def TwoTorsion (τ : W →* (Ω ≃ₐ[R] Ω)) (ψ : W →* GL (Fin 2) (order L)) : Prop :=
  ∀ (E : IntermediateField ℚ_[2] L) [FiniteDimensional ℚ_[2] E],
    ∀ T : W →* GL (Fin 2) (order E), (∀ i j, Continuous (fun g => (T g).val i j)) →
      (∀ g, (T g).val.map (orderMap E) = (ψ g).val) → Nonempty (TorsionPoints τ T)

theorem TwoTorsion.comparison (s : order L →+* k) (model : TwoTorsion τ (ρ.comp j))
    (ct : ∀ i l, Continuous (fun g => (ρ (j g)).val i l)) :
    ComparisonAtTwo s ρ (HasModel τ j) := by
  obtain ⟨E,fin,T,c,eq⟩ := finite_lattice (ρ.comp j) ct
  have : IsDiscreteValuationRing (order E) := order_dvr E
  obtain ⟨C⟩ := model E T c eq
  apply C.comparison (s.comp (orderMap E)) s
  intro g
  exact congrArg (fun M => Matrix.map M s) (eq g).symm

end
end ACSP.TwoLines.LatticeAtTwo
