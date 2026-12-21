import ACSP.DivisionFactorEquation

/-! # From standard local factors to the one coefficient used in Theorem B -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)


open ClassSet.Neighbor

open LocalInertia

open MeasureTheory
variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)


variable (recD : DivisionCorrespondence r.v D)

/-- Equality of the two Euler factors and of the conductor for the
local representations needed in the transfer. -/
def matchesDivisionFactors : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ V, Stable τ V → V ≠ ⊥ → V = ⊤) →
    2 < Module.finrank ℂ E → ∀ T, recD.corresponds τ T →
      ∃ fac : DivisionFactors, fac.functionalEquation (r := r) C τ ∧
        fac.matchesParameter (r := r) T

theorem normalizedTransfer.coefficients [ProperSpace D] [IsUltrametricDist D]
    (norm : ∀ x, ‖x‖ = C.absolute x) {S : Set (HeckeDataAt r.v)}
    (transfer : normalizedTransfer (r := r) J recD S)
    (matchT : matchesDivisionFactors (r := r) C recD) :
    normalizedTransfer (r := r) J (coefficientCorrespondence (r := r) C) S := by
  intro W c σ ad χ lc fin rat sc E _ _ _ τ sm ir large fac
  obtain ⟨f,hf,e,hs⟩ := transfer W c ad χ lc fin rat sc (E := E) τ sm ir large fac
  obtain ⟨coeff,eq,he⟩ := matchT τ sm ir large _ e
  have : Nontrivial E := (Module.finrank_pos_iff_of_free ℂ E).mp (by omega)
  exact ⟨f,hf,DivisionFactors.coefficient (r := r) C τ norm eq he,hs⟩

end
end ACSP.LocalGroups
