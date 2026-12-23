import ACSP.DepthAwayOfLevel

/-! # At the first principal level the rational similarity preserves all away conditions -/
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

set_option maxHeartbeats 3600000 in
theorem rational_scale_away (x : G₀) (hx : x ∈ (Γ₀ 1)) :
    (δ₀) (B.rational x) ∈ (T₀).B := by
  obtain ⟨g,rfl⟩ := A.integral (w₀) (c₀) (o₀) inputs.dense (m₀) 1 hx
  rw [principal_iff inputs cover A large,lifted_mem cover,pow_one] at hx
  obtain ⟨t,ht⟩ := (toPlane_range _).mpr (B.integral_change hx.2)
  have h := B.relation (toPlane g)
  rw [← ht] at h
  rw [← ht]
  exact (A.away_linear (w₀) (c₀) (o₀) inputs.dense t).mpr
    ((B.same_kernel ((Fact.out : p.Prime).odd_of_ne_two (by omega)) cover h).mp hx.1)

variable (a : (L₀).H ≃ₜ* (L₀).H) (sq : ∀ x, (δ₀) (B.rational x) = a ((δ₀) x))

include sq in
theorem scale_away
    (forward : ∀ x, a ((T₀).place.incl x) ∈ (T₀).B)
    (back : ∀ x, a.symm ((T₀).place.incl x) ∈ (T₀).B)
    (g : (L₀).H) : a g ∈ (T₀).B ↔ g ∈ (T₀).B := by
  refine ⟨?_,(T₀).away_of_level (m₀) 1 B.rational a sq
    (rational_scale_away inputs cover A large B) forward g⟩
  intro h
  have rev (x : G₀) : (δ₀) (B.conjugate.rational x) = a.symm ((δ₀) x) := by
    apply a.injective
    rw [B.reverse,← sq,MulEquiv.apply_symm_apply,
      ContinuousMulEquiv.apply_symm_apply]
  have e := (T₀).away_of_level (m₀) 1 B.conjugate.rational a.symm rev
    (rational_scale_away inputs cover A large B.conjugate) back _ h
  rwa [ContinuousMulEquiv.symm_apply_apply] at e

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
