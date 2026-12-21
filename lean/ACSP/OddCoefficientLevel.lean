import ACSP.TameFactorTransfer
import ACSP.OddFactorTransfer

/-! # The local coefficient and spherical Euler factors give the comparison at every level -/
namespace ACSP.Arithmetic.RamifiedPrime
open NumberField Hermitian Hermitian.QuaternionModel FiniteQuaternions
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D}
    (r : RamifiedPrime B) (norm : B.NormTheorem)

local notation "J" => algebras B norm (ordinary B)


open LocalGroups



set_option maxHeartbeats 3700000 in
theorem level_of_coefficients (hd : B.definite)
    {S : Set (HeckeDataAt r.v)} {e : PadicAlgCl 2 ≃+* ℂ}
    (transfer : normalizedTransfer (r := r.divisionPlace) (J)
      (coefficientCorrespondence (r := r.divisionPlace) (alg := r.completion.algebra)
        r.completion.model) S)
    (good : goodAttachment S e) (localMatch : wildCompatibility S e) :
    r.LevelForms norm := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  refine ⟨e,?_⟩
  exact factorTransfer.tame_level (r := r.divisionPlace) (alg := r.completion.algebra)
    (J) r.completion.model _ hd norm (PlaneCoordinates.norm_of_line r.model (J))
    r.prime_odd r.ramified.decay (normalizedTransfer.factors (r := r.divisionPlace) (J) _ transfer)
    (coefficientCorrespondence.tame (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model r.completion.norm_eq) good localMatch

end
end ACSP.Arithmetic.RamifiedPrime
