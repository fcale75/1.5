import ACSP.HurwitzProjectiveFirst

/-! # Dimensions for the projective congruence groups at all positive depths -/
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
open Multiplier

theorem projective_three (data : FirstActions)
    (normal : OddNormalizer (primeAt 3)
      (principalTower inputs cover A (p := 3) (by decide))) (j : ℕ) (pos : 0 < j) :
    binaryRank (gamma (3^j)) = 28 * 27^(j-1) :=
  (projective_rank inputs cover A (by decide : 2 < 3) j pos).trans
    (higher_three inputs cover A data normal j pos)

theorem projective_five (data : FirstActions)
    (normal : OddNormalizer (primeAt 5)
      (principalTower inputs cover A (p := 5) (by decide))) (j : ℕ) (pos : 0 < j) :
    binaryRank (gamma (5^j)) = 126 * 125^(j-1) + 2 :=
  (projective_rank inputs cover A (by decide : 2 < 5) j pos).trans
    (higher_five inputs cover A data normal j pos)

set_option maxHeartbeats 3500000 in
theorem projective_powers (central : TheoremB.arithmeticC ℚ)
    (spectral : TheoremB.spectralInputs ℚ) (transfer : OddTransfer)
    (cover : HoroballCover)
    (three : Splits (GroupSp (Fin 3) (ZMod 3)))
    (five : Splits (GroupSp (Fin 3) (ZMod 5)))
    (normal : ∀ (B : CubicLevel cover) (p : ℕ) [Fact p.Prime] (h : 2 < p),
      (p = 3 ∨ p = 5) → OddNormalizer (primeAt p)
        (principalTower (transfer.arithmetic central spectral) cover B h))
    (j : ℕ) (pos : 0 < j) :
    binaryRank (gamma (3^j)) = 28 * 27^(j-1) ∧
    binaryRank (gamma (5^j)) = 126 * 125^(j-1) + 2 := by
  have d := first_actions central spectral transfer cover three five
  have ar := transfer.arithmetic central spectral
  obtain ⟨B⟩ := cubic_level cover ar.dense
  exact ⟨projective_three ar cover B d (normal B 3 (by decide) (.inl rfl)) j pos,
    projective_five ar cover B d (normal B 5 (by decide) (.inr rfl)) j pos⟩

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
