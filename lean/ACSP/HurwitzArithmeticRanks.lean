import ACSP.HurwitzArithmeticComparison

/-! # Exact Hurwitz ranks at three and five from the arithmetic inputs

The proof includes the choice of the compact open, comparison of the
two reductions and the rank restriction at the prescribed prime.
-/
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
include inputs cover

set_option maxHeartbeats 2100000 in
theorem rank_at_three
    (multiplier : Subsingleton (H2 (Rep.trivial BinaryClosure
      (GroupSp (Fin 3) (ZMod 3)) BinaryClosure))) :
    binaryRank gammaThree = 28 :=
  rank_three cover multiplier
    (integral_comparison (integralThree cover) residue3 cover inputs rfl
      (fun _ => rfl) (by decide) (by decide) classes_three omegaThree)

set_option maxHeartbeats 2100000 in
theorem rank_at_five
    (multiplier : Subsingleton (H2 (Rep.trivial BinaryClosure
      (GroupSp (Fin 3) (ZMod 5)) BinaryClosure))) :
    binaryRank gammaFive = 128 :=
  rank_five cover multiplier
    (integral_comparison (integralFive cover) residue5 cover inputs rfl
      (fun _ => rfl) (by decide) (by decide) classes_five omegaFive)

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
