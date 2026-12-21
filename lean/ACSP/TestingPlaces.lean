import ACSP.SecondBall

/-!
# Removing finitely many places from the second test

The two inverted lattices are those of the isometry group and of the
stabilizer of the last basis vector. The remaining primes are counted
against all prime ideals of the number field.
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
variable {V : OpenSubgroup (groups B d).H}
    {A : AuxiliaryPrimes B 2}

def secondArithmetic (V : OpenSubgroup (M₀).H) (v : Pl) : Prop :=
  InvertedCSP (diagonal B d) ((M₀).factor v).incl.range V ∧
  stabilizerCSP (diagonal B d) V ((M₀).factor v).incl.range ∧
  ∀ b : Integral B v, insideSecond b d

def testing (A : AuxiliaryPrimes B 2) (V : OpenSubgroup (M₀).H) : Set Pl :=
  {v | (2 : 𝓞 F) ∉ v.asIdeal ∧ Nonempty (Integral B v) ∧ goodDiagonal d v ∧
    v ≠ A.w.prime ∧ v ≠ A.x.prime ∧ v ∉ Set.range (fun i => (A.v i).prime) ∧
    secondArithmetic (B := B) d V v}

theorem testing_cofinite (A : AuxiliaryPrimes B 2)
    (ar : ∀ᶠ v in cofinite, secondArithmetic (B := B) d V v) : testing d A V ∈ cofinite := by
  let E := insert A.w.prime (insert A.x.prime (Set.range fun i => (A.v i).prime))
  have fin : E.Finite := ((Set.finite_range _).insert _).insert _
  change ∀ᶠ v in cofinite, v ∈ testing d A V
  filter_upwards [almost_odd,splittings B,good_diagonal d,fin.compl_mem_cofinite,ar]
    with v odd split diag out h
  exact ⟨odd,split,diag,fun e => out (Or.inl e),fun e => out (Or.inr (Or.inl e)),
    fun m => out (Or.inr (Or.inr m)),h⟩

def testCount (A : AuxiliaryPrimes B 2) (V : OpenSubgroup (M₀).H) : Counting (testing d A V) :=
  (Counting.byNorm F).restrict (testing d A V)

theorem testing_positive (A : AuxiliaryPrimes B 2)
    (ar : ∀ᶠ v in cofinite, secondArithmetic (B := B) d V v) : (testCount d A V).Positive Set.univ :=
  Counting.positive_after F (testing_cofinite d A ar)

variable {d} (r : testing d A V)

abbrev testField := r.val.adicCompletion F

def splittingAt : Integral B r.val := r.property.2.1.some

theorem outside (i : F →ₐ[ℚ] ℚ_[A.t]) : r.val ≠ (A.v i).prime :=
  fun h => r.property.2.2.2.2.2.1 ⟨i,h.symm⟩

theorem arithmeticAt : secondArithmetic (B := B) d V r.val := r.property.2.2.2.2.2.2

def testFactor : SecondPlace (diagonal B d) (testField r) :=
  secondFactor (splittingAt r) d ((arithmeticAt r).2.2 _)

def testBall (J : LocalAlgebras B P) : Balls.Local (Coeff 2) P.norms.ν.ker (testField r) :=
  secondBall (splittingAt r) d J r.property.1

theorem test_central (cp : IsCompact (V : Set (M₀).H)) (dense : DenseRange (diagonal B d)) :
    Centrality (p (diagonal B d) V).ker (p (diagonal B d) V) (testFactor r).incl.range := by
  apply (testFactor r).central cp dense
  change InvertedCSP _ (secondPlace (splittingAt r) d).factor.incl.range _
  rw [(secondPlace (splittingAt r) d).range]
  exact (arithmeticAt r).1

theorem test_centralH (cp : IsCompact (V : Set (M₀).H)) :
    Centrality (subρ (diagonal B d) (B.stabilizer d) V).ker
      (subρ (diagonal B d) (B.stabilizer d) V) (testFactor r).perp.incl.range := by
  apply (testFactor r).centralH cp
  change stabilizerCSP _ _ (secondPlace (splittingAt r) d).factor.incl.range
  rw [(secondPlace (splittingAt r) d).range]
  exact (arithmeticAt r).2.1

end FiniteIsometries

end
end ACSP.Arithmetic
