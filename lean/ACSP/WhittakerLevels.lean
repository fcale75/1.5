import ACSP.KirillovNewvector
import ACSP.HilbertAuxiliaryTransfer

/-! # The local Whittaker equation supplies the newvector input for the split places -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke
open Hermitian Hermitian.QuaternionModel Weil Picard OddDivision LocalInertia
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2


def WhittakerFactors (forms : Set (FiniteFactors F)) (a : Conductors F) : Prop :=
  ∀ π ∈ forms, ∀ v : Pl, AwayFromTwo v →
    ∃ (p : (v.adicCompletion F)ˣ) (M : Kirillov.Model (π v).act p), M.zeta (a v (π v))

theorem WhittakerFactors.levels {forms : Set (FiniteFactors F)} {a : Conductors F}
    (h : WhittakerFactors forms a) : NewvectorLevels forms a := by
  intro π m v odd
  obtain ⟨p,M,eq⟩ := h π m v odd
  exact M.newvector (π v).smooth eq

end
end ACSP.LocalGroups
