import ACSP.DivisionNormInputs
import ACSP.SplitCuspidalParity

/-! # The division case above 2 using local norm indices -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {v : HeightOneSpectrum (𝓞 F)}
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

theorem SplitCuspidal.of_local_indices (two : (2 : 𝓞 F) ∈ v.asIdeal) (dv : B.divisionAt v)
    (degree : Even (localDegree v))
    (law : LocalNormAtTwo (QuadraticForms.quadraticReciprocity F) v two)
    (h : let C := QuadraticForms.quadraticReciprocity F
         ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
           twoSplitPlaces d J A ∧
           AtOdd.CuspidalInput J d (eligible d A) C (TwoLines.TraceZero (C.decomposition v))
             (DivisionReduction.atReduction J dv two) AtOdd.reduction) :
    SplitCuspidal d J :=
  SplitCuspidal.of_cyclic_index two dv degree (CyclicFirstInequality.of_norms law) h

end FiniteIsometries
end
end ACSP.Arithmetic
