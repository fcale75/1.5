import ACSP.ComplexSplitAtOdd
import ACSP.LocalTypesAtTwo

/-! # Comparison at two independent of the Hermitian form

At odd split places use newvectors and inertia on the complex
constituent. At the selected place above two only the spherical
and unramified norm character cases are required. -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles


open AtOdd LocalGroups
variable (J : LocalAlgebras B P)
set_option maxHeartbeats 3800000

def complexParity (r : Pl) : Prop :=
  ∃ ι : PadicAlgCl 2 ≃+* ℂ, ComplexSplitAtOdd J ι ∧
    (∀ s : B.completed r ≃ₐ[r.adicCompletion F] SplitUnitary.Two (r.adicCompletion F),
      (∀ x, s (star x) = adjugate (s x)) →
        ComplexAtPlace J ι (SplitReduction.chart J s).symm (sphericalTwo r)
          (fun ρ => LocalLattices r (LocalInertia.dualTwo.comp ρ))) ∧
    (B.divisionAt r → ComplexAtPlace J ι (ContinuousMulEquiv.refl (L.G r))
      (normCharacterTwo (P := P) r) TwoLines.Period.steinberg)

theorem complexParity.geometric (hd : B.definite) (law : B.NormTheorem)
    (two : (2 : 𝓞 F) ∈ r.asIdeal) (h : complexParity J r) (d : Fin 3 → Fˣ) :
    GeometricParity d J r two := by
  obtain ⟨ι,away,split,div⟩ := h
  refine ⟨ι,away.geometric J d ι hd law,?_,?_⟩
  · intro ns
    exact sphericalTwo.geometric J ι two hd law _ (SplitReduction.splitting ns).choose_spec
      (split _ (SplitReduction.splitting ns).choose_spec)
  intro dv
  exact normCharacterTwo.geometric J ι two hd law dv (div dv)

end FiniteIsometries
end
end ACSP.Arithmetic
