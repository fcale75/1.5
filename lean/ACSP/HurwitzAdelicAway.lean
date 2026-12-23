import ACSP.DepthSingleScale

/-! # A rational scalar of norm p preserves the full away condition -/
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

variable (inputs : ArithmeticInputs J) (cover : HoroballCover)
open Sp.Parameter.Depth
variable (A : CubicLevel cover)
variable {p : ℕ} [Fact p.Prime] (large : 2 < p)
local notation "w₀" => primeAt p
local notation "o₀" => primeAt_odd p large
local notation "c₀" => Nonempty.some (hamilton_integral (primeAt p) (primeAt_odd p large))
local notation "m₀" => generator_mem (primeAt p) (primeUnit_value p)
local notation "Γ₀" j:max => principalGroup inputs cover A large j
variable (B : PrimeScalar p)
local notation "T₀" => principalTower inputs cover A large
local notation "q₀" => secondPlace (c₀) signature
local notation "a₀" => adelicScale hamilton signature B.unit B.unit_norm
local notation "f₀" => localScale hamilton signature B.unit B.unit_norm
local notation "e₀" => almost_scale hamilton signature B.unit B.unit_norm

theorem adelic_scale_square (x : G₀) : (δ₀) (B.rational x) = (a₀) ((δ₀) x) :=
  scale_square hamilton signature B.unit B.unit_norm x

set_option maxHeartbeats 3500000 in
theorem adelic_scale_away (g : (L₀).H) :
    (a₀) g ∈ (T₀).B ↔ g ∈ (T₀).B := by
  refine scale_away inputs cover A large B (a₀) (adelic_scale_square B) ?_ ?_ g
  · intro x
    have t := (L₀).component_chart (f₀) (e₀) (q₀) x
    exact t.symm ▸ (T₀).whole _
  intro x
  have t := (L₀).component_chart_inv (f₀) (e₀) (q₀) x
  exact t.symm ▸ (T₀).whole _

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
