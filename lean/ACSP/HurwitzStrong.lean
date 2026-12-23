import ACSP.HurwitzArithmeticRanks
import ACSP.TheoremBSpectral
import ACSP.BinaryStabilizerCentrality
import ACSP.FrameStrong

/-! # Strong approximation and centrality for the two Hamilton groups -/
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

theorem real_signature :
    Signature (hamilton.hermitian signature) (σ₀) (basis Q 0) (-1) := by
  apply diagonal_signature (B := hamilton) (d := signature) hamilton_definite 0
  · change (σ₀) (-1) < 0
    simp
  · intro i ne
    fin_cases i
    · exact (ne rfl).elim
    · change 0 < (σ₀) 1
      simp
    · change 0 < (σ₀) 1
      simp
  · intro ν ne
    exact (ne (Subsingleton.elim _ _)).elim

set_option maxHeartbeats 3500000 in
theorem arithmetic_of_surfaces (data : SplitDefinite signature J)
    (central : TheoremB.arithmeticC ℚ) (surf : (Q₀).Surfaces) :
    ArithmeticInputs J := by
  have : CharZero Q := (RingHom.charZero_iff (algebraMap ℚ Q).injective).mp inferInstance
  have neg : (σ₀) (signature 0).val < 0 := real_signature.2.1
  have pos : 0 < (σ₀) (signature 1).val := by
    change 0 < (σ₀) 1
    simp
  have plane := strong_indefinite (d := signature) (i := 0) (j := 1) hamilton_norms neg pos
  have pair := strong_indefinite (d := firstTwo signature) (i := 0) (j := 1) hamilton_norms neg pos
  have c := (from_affine hamilton signature (central.central _ _ _ (σ₀))).rank hamilton_definite
  have b := (from_affine hamilton (firstTwo signature)
    (central.central _ _ _ (σ₀))).rank hamilton_definite
  exact ⟨data,⟨(F₀).strong_stabilizer_of_dense (standard hamilton signature) pair.dense,
    frame_approximation hamilton_definite real_signature⟩,surf,
    central_at_finite_place hamilton signature (σ₀) hamilton_norms (i := 0) (j := 1) neg pos c,
    binary_centrality hamilton_norms neg pos b.pairs,pair.dense,plane.dense⟩

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
