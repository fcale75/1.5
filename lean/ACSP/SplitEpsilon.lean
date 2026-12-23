import ACSP.KirillovAtPlace

/-! # From multiplicity one and local epsilon comparison to the split conductor -/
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



open ClassSet.Kirillov

def SplitEpsilon (forms : Set (FiniteFactors F)) (ll : Correspondence F) : Prop :=
  ∀ π ∈ forms, ∀ v : Pl, AwayFromTwo v →
    ¬ FiniteDimensional ℂ (π v).V ∧
    ∀ {p : (v.adicCompletion F)ˣ} (M : Model (π v).act p) (a : ℕ),
      M.exponent a → (ll v (π v)).artin a

theorem SplitEpsilon.comparison {forms : Set (FiniteFactors F)} {ll : Correspondence F}
    (h : SplitEpsilon forms ll)
    (unique : ∀ π ∈ forms, ∀ v : Pl, AwayFromTwo v →
      ∀ ψ : v.adicCompletion F →+ Additive ℂˣ, PrimitiveLocal (v := v) ψ →
        multiplicityOne (π v).act ψ) : WhittakerComparison forms ll := by
  intro π mem v away
  obtain ⟨inf,cmp⟩ := h π mem v away
  obtain ⟨ψ,hp⟩ := primitive_local (F := F) (v := v) (k := ℂ)
  obtain ⟨p,M,_⟩ := (π v).kirillov inf hp (unique π mem v away ψ hp)
  exact ⟨p,M,cmp M⟩

end
end ACSP.LocalGroups
