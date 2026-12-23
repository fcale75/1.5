import ACSP.HurwitzScaleNormalizer

/-! # A normalizer of multiplier p for the tower at p -/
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
local notation "K₀" => HeightOneSpectrum.adicCompletion ℚ (primeAt p)
local notation "σ₀" => algebraMap ℚ (K₀)

set_option maxHeartbeats 4200000 in
def scalarNormalizer : (T₀).Normalizer (primeUnit p) where
  rational := B.rational
  adelic := a₀
  square := adelic_scale_square B
  away := adelic_scale_away inputs cover A large B
  M := scaleMatrix hamilton signature B.unit (w₀) (c₀)
  mult x y := by
    have e := scale_matrix_mult hamilton signature B.unit B.unit_norm (w₀) (c₀) x y
    rw [show (PrimeScalar.multiplier p).val = (p : ℚ) from rfl,map_natCast] at e
    exact e
  local_action := scale_matrix_act hamilton signature B.unit B.unit_norm (w₀) (c₀)

include B in
theorem has_normalizer : OddNormalizer (w₀) (T₀) := by
  exact ⟨primeUnit p,1,primeUnit_value p,by decide,⟨scalarNormalizer inputs cover A large B⟩⟩

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
