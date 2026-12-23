import ACSP.HurwitzCubicMotion

/-! # Detecting the two actions in the computed cubic summands -/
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


open FiniteModel.Blocks Inflation
set_option maxHeartbeats 2600000 in
theorem motion_three
    (multiplier : Subsingleton (H2 (Rep.trivial BinaryClosure
      (GroupSp (Fin 3) (ZMod 3)) BinaryClosure))) :
    CubicMotion canonicalThree 3 BinaryClosure := by
  have coords : comparisonThree :=
    integral_comparison (integralThree cover) residue3 cover inputs rfl
      (fun _ => rfl) (by decide) (by decide) classes_three omegaThree
  obtain ⟨_,a,b⟩ := dimensions_three canonicalThree quotientThree omegaThree
    (reduction3_on _ (third_root omegaThree) quotientThree) multiplier
    (injective_three cover quotientThree omegaThree) coords
  exact cubic_motion quotientThree canonicalThree _ (third_root omegaThree)
    (by rw [a]; decide) (by rw [b]; decide)

set_option maxHeartbeats 2600000 in
theorem motion_five
    (multiplier : Subsingleton (H2 (Rep.trivial BinaryClosure
      (GroupSp (Fin 3) (ZMod 5)) BinaryClosure))) :
    CubicMotion canonicalFive 5 BinaryClosure := by
  have coords : comparisonFive :=
    integral_comparison (integralFive cover) residue5 cover inputs rfl
      (fun _ => rfl) (by decide) (by decide) classes_five omegaFive
  obtain ⟨_,a,b⟩ := dimensions_five canonicalFive quotientFive omegaFive
    (reduction5_on _ (third_root omegaThree) quotientFive) multiplier
    (injective_five cover quotientFive omegaFive) coords
  exact cubic_motion quotientFive canonicalFive _ (fifth_twist omegaFive)
    (by rw [a]; decide) (by rw [b]; decide)

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
