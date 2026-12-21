import ACSP.ComplexFactorTransfer
import ACSP.OddHeckeIdeals
import ACSP.WildTraceReduction
import ACSP.OddDimensionTest

/-! # The odd ramified place in Theorem B

Recover the residual comparison used by odd_hecke_ideals from complex transfer,
the local depth formula, Galois attachment, and trace compatibility on wild inertia. -/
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


set_option maxHeartbeats 3000000 in
theorem residual_of_factors (hd : B.definite)
    (recD : DivisionCorrespondence r.v r.completion.Carrier)
    {S : Set (HeckeDataAt r.v)} {k : Type} [Field k] [CharP k 2]
    {e : PadicAlgCl 2 ≃+* ℂ} {π : OddDivision.order (PadicAlgCl 2) →+* k}
    (transfer : factorTransfer (r := r.divisionPlace) (J) recD S)
    (preserve : preservesDivisionDepth (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model recD)
    (good : goodAttachment S e) (localMatch : wildCompatibility S e) :
    ResidualDepthAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model (J).points e π := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have residual : ∀ h ∈ S, h.residualMatch e π := by
    intro h hs
    obtain ⟨ρ,hρ⟩ := good h hs
    exact hρ.residual_of_wild (localMatch h hs) π
  apply depthTransferAtLevel.residualDepth (r := r.divisionPlace) (alg := r.completion.algebra)
    r.completion.model r.odd _ good residual
  exact factorTransfer.at_level (r := r.divisionPlace) (alg := r.completion.algebra)
    (J) r.completion.model recD hd norm (PlaneCoordinates.norm_of_line r.model (J))
    r.prime_odd r.ramified.decay transfer preserve

end
end ACSP.Arithmetic.RamifiedPrime
