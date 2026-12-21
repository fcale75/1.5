import ACSP.ClassicalTests
import ACSP.SplitArithmetic

/-!
# Split case of Theorem B on the finite adelic isometry group

The remaining hypotheses about the definite quaternion algebra concern
the compact quotient, strong approximation, global units, reciprocity,
classical eigenforms and the arithmetic at places
above two. The action, its restrictions and the density argument are
evaluated at finite primes of F. The proof uses only finite samples of primes
with positive total proportion. No ordering by norm is required.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}

local notation "Pl" => HeightOneSpectrum (𝓞 F)

attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
open Module SplitUnitary Sp.Line
variable {P : LocalGroups.LocalNorms (F := F) L}


attribute [local instance] FiniteIdeles.proper
open HamiltonSplit
open scoped Quaternion
variable {v : HeightOneSpectrum (𝓞 F)} (c : Integral B v) (d : Fin 3 → Fˣ)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "Qᵥ" => B.localModel (algebraMap F (v.adicCompletion F))
local notation "dᵥ" => localDiagonal d (algebraMap F (v.adicCompletion F))

namespace FiniteIsometries
local notation "S" => factors B d
local notation "s" => standard B d
local notation "Q" => IsometryFactors.actions (factors B d) (standard B d)
local notation "M₀" => groups B d

open AmbientPlane.LocalActions ClassSet
variable {d} (J : LocalAlgebras B P)

structure SplitHypotheses (V : OpenSubgroup (groups B d).H) : Prop where
  unitary : (Q).UnitaryHypotheses V
  invertedAndDense : ∀ᶠ v in cofinite, secondArithmetic (B := B) d V v
  compact : CompactSpace (P.norms.ν.ker ⧸ J.points.normOne.range)
  units : FiniteIdeles.Chevalley F
  definite : FiniteIdeles.TestsAway F ∧ ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
    ClassicalTests J A V ∧ ∃ R : Counting Pl, R.Positive Set.univ ∧
      (Balls.HasBall (R.restrict (testing d A V)) (fun r : testing d A V => testBall r J)
        J.points.normOne.range → ∀ v : Balls.Place F, (2 : 𝓞 F) ∈ v.asIdeal →
          (B.divisionAt v ↔ Odd (localDegree v)))

variable {J} {V : OpenSubgroup (groups B d).H}

set_option maxHeartbeats 900000 in
theorem SplitHypotheses.arithmetic (H : SplitHypotheses J V)
    (hd : B.definite)
    (cp : IsCompact (V : Set (M₀).H)) (dense : DenseRange (diagonal B d)) :
    SplitArithmetic (diagonal B d) V := by
  refine ⟨fun ℓ _ _ => H.unitary.setups cp dense ℓ,?_⟩
  obtain ⟨test,b,atLarge⟩ := H.definite
  obtain ⟨A,lt,h⟩ := H.unitary.choose 2 b
  obtain ⟨forms,R,pos,two⟩ := atLarge A lt
  have tests := forms.definite hd test H.units H.compact
  exact ⟨h.setup cp dense,P.norms.ν.ker,testing d A V,_,_,inferInstance,testField,_,_,
    (fun _ => inferInstance),(fun _ => inferInstance),
    R.restrict (testing d A V),fun r => testBall r J,J.points.normOne.range,
    ⟨concreteAxis J h cp dense tests⟩,norm_classes J H.compact,
    pos.restrict (mem_cofinite.mp (testing_cofinite d A H.invertedAndDense)),two⟩

end FiniteIsometries

end
end ACSP.Arithmetic
