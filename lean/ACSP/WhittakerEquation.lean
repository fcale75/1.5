import ACSP.KirillovBezout

/-! # Newvector levels from the functional equation in lowest terms -/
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


def WhittakerEquation (forms : Set (FiniteFactors F)) (a : Conductors F) : Prop :=
  ∀ π ∈ forms, ∀ v : Pl, AwayFromTwo v →
    ∃ (p : (v.adicCompletion F)ˣ) (M : Kirillov.Model (π v).act p), M.equation (a v (π v))

theorem WhittakerEquation.factors {forms : Set (FiniteFactors F)} {a : Conductors F}
    (h : WhittakerEquation forms a) : WhittakerFactors forms a := by
  intro π m v odd
  obtain ⟨p,M,eq⟩ := h π m v odd
  exact ⟨p,M,M.bezout (π v).smooth eq⟩

theorem WhittakerEquation.levels {forms : Set (FiniteFactors F)} {a : Conductors F}
    (h : WhittakerEquation forms a) : NewvectorLevels forms a := h.factors.levels

end
end ACSP.LocalGroups
