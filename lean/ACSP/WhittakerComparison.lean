import ACSP.WhittakerConductor
import ACSP.WeightTwoConductors

/-! # The only remaining comparison for the split conductor is local Langlands

The arithmetic form is generic, so admits a Kirillov model. Compare
the exponent of its normalized local functional equation with the
Artin exponent. Neither the existence of the local functional equation
nor the level of the representation enters the comparison as a premise
to be supplied for the family. -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke
open Hermitian Hermitian.QuaternionModel Weil Picard OddDivision LocalInertia
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2



def WhittakerComparison (forms : Set (FiniteFactors F)) (ll : Correspondence F) : Prop :=
  ∀ π ∈ forms, ∀ v : Pl, AwayFromTwo v →
    ∃ (p : (v.adicCompletion F)ˣ) (M : Kirillov.Model (π v).act p),
      ∀ a, M.exponent a → (ll v (π v)).artin a

theorem WhittakerComparison.conductors {forms : Set (FiniteFactors F)} {ll : Correspondence F}
    (h : WhittakerComparison forms ll) :
    ∃ a : Conductors F, NewvectorLevels forms a ∧ LocalConductors forms ll a := by
  classical
  have pick (v : Pl) (r : GLFactor v) :
      ∃ a : ℕ, (AwayFromTwo v ∧ ∃ π ∈ forms, π v = r) →
        newvectorConductor r.act a ∧ (ll v r).artin a := by
    by_cases hh : AwayFromTwo v ∧ ∃ π ∈ forms, π v = r
    · obtain ⟨away,π,mem,rfl⟩ := hh
      obtain ⟨p,M,cmp⟩ := h π mem v away
      obtain ⟨a,ha,_⟩ := M.unique_exponent (π v).smooth
      exact ⟨a,fun _ => ⟨(M.exponent_iff_level (π v).smooth a).mp ha,cmp a ha⟩⟩
    exact ⟨0,fun falseCase => (hh falseCase).elim⟩
  choose a ha using pick
  exact ⟨a,fun π mem v away => (ha v (π v) ⟨away,π,mem,rfl⟩).1,
    fun π mem v away => (ha v (π v) ⟨away,π,mem,rfl⟩).2⟩

end
end ACSP.LocalGroups
