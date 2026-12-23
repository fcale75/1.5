import ACSP.HurwitzClassicalInputs

/-! # The Hurwitz example at levels 3 and 5

The centrality and Picard hypotheses are the ones in Theorem B over ℚ.
OddTransfer uses classical forms for Hamilton's algebra at odd places.
The other inputs are the horoball cover and Steinberg's multiplier
theorem for the two linear symplectic groups.
-/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open ACSP.Arithmetic Topology Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open FiniteIsometries
open Words Sp FiniteModel LevelSpace
open groupCohomology OddDivision
open LocalGroups FiniteIdeles ClassSet
local notation "J₀" => FiniteQuaternions.algebras hamilton hamilton_norms
  (FiniteQuaternions.ordinary hamilton)

set_option maxHeartbeats 4200000 in
theorem both_ranks (central : TheoremB.arithmeticC ℚ) (spectral : TheoremB.spectralInputs ℚ)
    (transfer : OddTransfer) (cover : HoroballCover)
    (three : Subsingleton (H2 (Rep.trivial BinaryClosure
      (GroupSp (Fin 3) (ZMod 3)) BinaryClosure)))
    (five : Subsingleton (H2 (Rep.trivial BinaryClosure
      (GroupSp (Fin 3) (ZMod 5)) BinaryClosure))) :
    binaryRank gammaThree = 28 ∧ binaryRank gammaFive = 128 := by
  have inputs := transfer.arithmetic central spectral
  exact ⟨rank_at_three inputs cover three, rank_at_five inputs cover five⟩

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
