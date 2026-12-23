import ACSP.HurwitzConcreteTower

/-! # The two towers, conditional only on the odd normalizers in addition to the first-level inputs -/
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

def principalGroup (j : ℕ) : Subgroup (G₀) :=
  (principalTower inputs cover A large).gamma (generator_mem _ (primeUnit_value p)) j

variable (data : FirstActions)
include data

set_option maxHeartbeats 3100000 in
theorem higher_three
    (normal : OddNormalizer (primeAt 3)
      (principalTower inputs cover A (p := 3) (by decide))) (j : ℕ) (pos : 0 < j) :
    binaryRank (principalGroup inputs cover A (p := 3) (by decide) j) =
      28 * 27^(j-1) := by
  obtain ⟨M⟩ := tower_reduction inputs cover A (by decide : 2 < 3) (integralThree cover)
    residue3 rfl (fun _ => rfl)
  exact matched_three hurwitz_generated data cover _ M
    (tower_first inputs cover A (by decide : 2 < 3)) normal j pos

set_option maxHeartbeats 3100000 in
theorem higher_five
    (normal : OddNormalizer (primeAt 5)
      (principalTower inputs cover A (p := 5) (by decide))) (j : ℕ) (pos : 0 < j) :
    binaryRank (principalGroup inputs cover A (p := 5) (by decide) j) =
      126 * 125^(j-1) + 2 := by
  obtain ⟨M⟩ := tower_reduction inputs cover A (by decide : 2 < 5) (integralFive cover)
    residue5 rfl (fun _ => rfl)
  exact matched_five hurwitz_generated data cover _ M
    (tower_first inputs cover A (by decide : 2 < 5)) normal j pos

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
