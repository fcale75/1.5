import ACSP.WDAtPlace
import ACSP.WDSplitAtOdd

/-! # The same good-place convention for both parity arguments -/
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

def parityWD (r : Pl) : Prop :=
  ∃ ι : PadicAlgCl 2 ≃+* ℂ, WDSplitAtOdd J ι ∧
    (∀ s : B.completed r ≃ₐ[r.adicCompletion F] SplitUnitary.Two (r.adicCompletion F),
      (∀ x, s (star x) = adjugate (s x)) →
        WDAtPlace J ι (SplitReduction.chart J s).symm (sphericalTwo r)
          (fun ρ => LocalLattices r (LocalInertia.dualTwo.comp ρ))) ∧
    (B.divisionAt r → WDAtPlace J ι (ContinuousMulEquiv.refl (L.G r))
      (normCharacterTwo (P := P) r) TwoLines.Period.steinberg)

theorem parityWD.complex (hd : B.definite) (law : B.NormTheorem)
    (h : parityWD J r) : complexParity J r := by
  obtain ⟨ι,away,split,div⟩ := h
  refine ⟨ι,away.complex J ι hd law,?_,?_⟩
  · intro s adj
    exact WDAtPlace.complex J ι _ _ _ (split s adj)
  intro dv
  exact WDAtPlace.complex J ι _ _ _ (div dv)

end FiniteIsometries
end
end ACSP.Arithmetic
