import ACSP.HurwitzAxisRank
import ACSP.SplitProduct

/-! # Keeping one prescribed odd prime among the second places -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L}
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
namespace FiniteIsometries
open AmbientPlane.LocalActions ClassSet
variable {d : Fin 3 → Fˣ} {V : OpenSubgroup (groups B d).H} {A : AuxiliaryPrimes B 2}
    {J : LocalAlgebras B P}

theorem testing_of_larger {q : ℕ} [Fact q.Prime] (v : HeightOneSpectrum (𝓞 F))
    (above : (q : 𝓞 F) ∈ v.asIdeal) (larger : q < A.t)
    (odd : (2 : 𝓞 F) ∉ v.asIdeal) (split : Nonempty (Integral B v))
    (good : goodDiagonal d v) (ar : secondArithmetic (B := B) d V v) :
    v ∈ testing d A V := by
  refine ⟨odd,split,good,?_,?_,?_,ar⟩
  · exact (EmbeddingPrime.away A.w.σ above (larger.trans A.tm).ne').symm
  · exact (EmbeddingPrime.away A.x.σ above ((larger.trans A.tm).trans A.mn).ne').symm
  rintro ⟨i,hi⟩
  exact EmbeddingPrime.away (A.v i).σ above larger.ne' hi

end FiniteIsometries
end
end ACSP.Arithmetic
