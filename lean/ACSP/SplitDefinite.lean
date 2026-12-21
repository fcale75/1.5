import ACSP.CompactNormOne
import ACSP.UnitPowerTest
import ACSP.SecondApproximation
import ACSP.SplitProduct
import ACSP.SplitStandard

/-!
# The primes used for the definite quaternion algebra

The set only removes primes above two, primes with bad integral
coordinates, and the specified auxiliary places. The lattice level
is immaterial because the same two higher rank theorems work at
every level.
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
variable (A : AuxiliaryPrimes B 2) (J : LocalAlgebras B P)

def eligible : Set Pl :=
  {v | (2 : 𝓞 F) ∉ v.asIdeal ∧ Nonempty (Integral B v) ∧ goodDiagonal d v ∧
    v ≠ A.w.prime ∧ v ≠ A.x.prime ∧ v ∉ Set.range (fun i => (A.v i).prime)}

def regularAt (B : QuaternionModel F D) (v : Pl) : Prop :=
  (2 : 𝓞 F) ∉ v.asIdeal ∧ Nonempty (Integral B v)

def parityAtTwo (S₀ : Set Pl) (good : ∀ r : S₀, regularAt B r.val) : Prop :=
  ∃ R : Counting Pl, R.Positive Set.univ ∧
    (Balls.HasBall (R.restrict S₀) (fun r : S₀ => secondBall (good r).2.some d J (good r).1)
      J.points.normOne.range → ∀ v : Balls.Place F, (2 : 𝓞 F) ∈ v.asIdeal →
        (B.divisionAt v ↔ Odd (localDegree v)))

structure SplitDefinite (d : Fin 3 → Fˣ) (J : LocalAlgebras B P) : Prop where
  classical : FiniteIdeles.Chevalley F ∧ FiniteIdeles.TestsAway F ∧
    ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
    (∀ l, StrongAway (J.points.diagonal.comp Unitary.toUnits) (fun v => (P.norms.n v).ker)
      (A.v l).prime) ∧
    (∀ l, ∀ r : eligible d A,
      let q := secondBall r.property.2.1.some d J r.property.1
      (firstGL d J (A.v l)).classicalAt J.points q (J.firstLine d (A.v l))) ∧
    parityAtTwo d J (eligible d A) (fun r => ⟨r.property.1,r.property.2.1⟩)

variable {d J}

theorem testing_eq {V : OpenSubgroup (groups B d).H}
    (ar : ∀ v, secondArithmetic (B := B) d V v) : testing d A V = eligible d A := by
  ext v
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,ar v⟩⟩

set_option maxHeartbeats 900000 in
theorem SplitDefinite.hypotheses [IsTotallyReal F] (data : SplitDefinite d J)
    (hd : B.definite) (strong : (Q).SplitStrong) (surf : (Q).Surfaces)
    (higher : ∀ v, InvertedAt (diagonal B d) v)
    (smaller : ∀ v, InvertedAt ((diagonal B d).comp (B.stabilizer d).subtype) v)
    (V : OpenSubgroup (M₀).H) : SplitHypotheses J V := by
  have ar (v : Pl) := second_arithmetic d strong (higher v) (smaller v) V
  obtain ⟨units,test,b,cl⟩ := data.classical
  refine ⟨unitary_of_surfaces hd strong higher surf V,Eventually.of_forall ar,
    J.compact_normOne,units,test,b,?_⟩
  intro A gt
  obtain ⟨approx,forms,two⟩ := cl A gt
  refine ⟨⟨fun l => LocalGroups.Split.strong_of_away (approx l),fun l r => ?_⟩,?_⟩
  · let w : eligible d A := ⟨r.val,(Set.ext_iff.mp (testing_eq A ar) r.val).mp r.property⟩
    exact forms l w
  change parityAtTwo d J (testing d A V) (fun r => ⟨r.property.1,r.property.2.1⟩)
  have carry (T : Set Pl) (good : ∀ r : T, regularAt B r.val) (eq : T = eligible d A) :
      parityAtTwo d J T good := by
    subst T
    exact two
  exact carry _ _ (testing_eq A ar)

end FiniteIsometries
end
end ACSP.Arithmetic
