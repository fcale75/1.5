import ACSP.HurwitzStrong

/-! # The surface for the Hamilton plane from the spectral input of Theorem B -/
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

set_option maxHeartbeats 4500000 in
theorem hamilton_surfaces (spectral : TheoremB.spectralInputs ℚ) : (Q₀).Surfaces := by
  obtain ⟨spec,art,surf⟩ := spectral.geometric.picard.surfaces
  have neg : (σ₀) (signature 0).val < 0 := real_signature.2.1
  have pos : ∀ ν : ℚ →+* ℝ, ν ≠ (σ₀) → 0 < ν (signature 0).val :=
    fun _ ne => (ne (Subsingleton.elim _ _)).elim
  obtain ⟨ball⟩ := Picard.BallCoordinates.exists_of_signs
    (a := hamilton.a) (c := signature 0) (fun ν => (hamilton_definite ν).1) neg
  obtain ⟨tower,van⟩ := surf (σ₀) (signature 0) ⟨neg,pos⟩ _ ball
  have sep := (ball.surface (tower.compared art van)).infinite.analytic.separation neg pos
  have unit := (sep.fixed neg pos).unitary (fun ν => (hamilton_definite ν).1)
  exact AmbientPlane.LocalActions.surfaces ((F₀).plane_standard (standard hamilton signature))
    (unit.surface hamilton_definite real_signature)

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
