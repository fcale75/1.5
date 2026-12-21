import ACSP.ClassicalAtSplit
import ACSP.ConcreteAxis
import ACSP.HamiltonPrime

/-! # Applying the classical comparison on the definite quaternion algebra -/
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
variable {d} {V : OpenSubgroup (groups B d).H} {A : AuxiliaryPrimes B 2}
    (J : LocalAlgebras B P)
    (r : testing d A V)

theorem test_restriction (g : SL (testField r)) :
    (secondGL (splittingAt r) d J).factor.incl (SpecialLinearGroup.toGL g) =
      ((testBall r J).i g).val := by
  have eq : (testBall r J).i = secondLine (splittingAt r) d J :=
    (local_ball (splittingAt r) d J r.property.1).choose_spec.2.1
  rw [eq,second_SL]

theorem test_continuous : Continuous (testBall r J).i := by
  have eq : (testBall r J).i = secondLine (splittingAt r) d J :=
    (local_ball (splittingAt r) d J r.property.1).choose_spec.2.1
  rw [eq]
  exact continuous_second (splittingAt r) d J

structure ClassicalTests (A : AuxiliaryPrimes B 2) (V : OpenSubgroup (groups B d).H) : Prop where
  strong : ∀ l, (firstGL d J (A.v l)).strong J.points
  forms : ∀ l, ∀ r : testing d A V, (firstGL d J (A.v l)).classicalAt J.points
    (testBall r J) (J.firstLine d (A.v l))

variable {J}

set_option maxHeartbeats 1200000 in
theorem ClassicalTests.definite (H : ClassicalTests J A V) (hd : B.definite)
    (test : FiniteIdeles.TestsAway F) (ch : FiniteIdeles.Chevalley F)
    (cp : CompactSpace (P.norms.ν.ker ⧸ J.points.normOne.range)) :
    definiteTests J A V := by
  intro l w
  let p := firstGL d J (A.v l)
  let q := testBall w J
  exact p.unary_tests J.points (first_SL d J (A.v l)) cp hd ch q
    test (H.strong l) (test_continuous J w) (H.forms l w) A.params A.large
    ((A.v l).axis_pair d)

end FiniteIsometries

end
end ACSP.Arithmetic
