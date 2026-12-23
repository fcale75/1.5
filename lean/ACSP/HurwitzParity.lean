import ACSP.HurwitzStrong
import ACSP.SplitCuspidalParity
import ACSP.ParitySatake

/-! # The Hamilton local invariant at 2 is already the required one -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open ACSP.Arithmetic Topology Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => hamilton.completed v
local notation "ι" => scalarMap v
open FiniteIsometries
local notation "F₀" => factors hamilton signature
local notation "L₀" => groups hamilton signature
local notation "δ₀" => diagonal hamilton signature
local notation "G₀" => Form.group (hamilton.hermitian signature)
open Words Sp FiniteModel LevelSpace
open groupCohomology OddDivision
local notation "Q₀" => IsometryFactors.actions (factors hamilton signature)
  (standard hamilton signature)
variable {L : LocalGroups (HeightOneSpectrum (𝓞 ℚ))}
    {P : LocalGroups.LocalNorms (F := ℚ) L}
    {J : LocalAlgebras hamilton P}
local notation "σ₀" => algebraMap ℚ ℝ
local instance : Fact (∀ r : ℚ, r ^ 2 ≠ hamilton.a + 0*r) := hamilton.field_condition
open FiniteIdeles

theorem hamilton_parity (two : (2 : 𝓞 ℚ) ∈ v.asIdeal) :
    hamilton.divisionAt v ↔ Odd (localDegree v) := by
  have eq : hamilton.divisionAt v ↔ hamiltonAt v := by
    have aux (f : ℚ →+* (Kᵥ)) :
        NoZeroDivisors (hamilton.Local f) ↔ hamiltonAt v := by
      have e : f (-1) = -1 := by rw [map_neg,map_one]
      exact Iff.of_eq (congrArg (fun a : Kᵥ =>
        NoZeroDivisors (QuaternionAlgebra (Kᵥ) a 0 a)) e)
    exact aux _
  exact eq.trans ((LocalHamilton.at_place v).trans (and_iff_right two))

set_option maxHeartbeats 3500000 in
theorem hamilton_definite_data (cond : SplitConductors signature J) :
    SplitDefinite signature J := by
  apply SplitParameters.forms _ hamilton_definite hamilton_norms
  obtain ⟨b,large⟩ := cond.eventual hamilton_definite hamilton_norms
  obtain ⟨count,pos,_⟩ := sample_counting (arithmeticPrimes ℚ)
  refine ⟨QuadraticForms.quadraticReciprocity ℚ,b,fun A gt => ?_⟩
  exact ⟨splitNewvectors.two_places hamilton_definite hamilton_norms (large A gt),
    count,pos,fun _ w hw => hamilton_parity w hw⟩

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
