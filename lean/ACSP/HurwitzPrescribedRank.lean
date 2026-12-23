import ACSP.HurwitzConcreteRank

/-! # Rank at any prescribed odd prime in the rational split case

Choose the auxiliary primes larger than the prime being tested. Thus
the place remains available for the definite quaternion argument.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D] [CharZero D]
    {B : QuaternionModel ℚ D} {L : LocalGroups (HeightOneSpectrum (𝓞 ℚ))}
    {P : LocalGroups.LocalNorms (F := ℚ) L}
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
namespace FiniteIsometries
open AmbientPlane.LocalActions ClassSet
variable {d : Fin 3 → ℚˣ} {V : OpenSubgroup (groups B d).H} {A : AuxiliaryPrimes B 2}
    {J : LocalAlgebras B P}
local notation "Q₀" => IsometryFactors.actions (factors B d) (standard B d)
local notation "G₀" => groups B d
local notation "π₀" => p (diagonal B d) V

set_option maxHeartbeats 1200000 in
omit [CharZero D] in
theorem SplitHypotheses.for_rank (H : SplitHypotheses J V)
    (hd : B.definite) (q : ℕ) :
    ∃ A : AuxiliaryPrimes B 2, q < A.t ∧ (Q₀).ComparisonAt V A ∧ definiteTests J A V := by
  obtain ⟨test,b,large⟩ := H.definite
  obtain ⟨A,gt,h⟩ := H.unitary.choose 2 (max b q)
  obtain ⟨hb,hq⟩ := max_lt_iff.mp gt
  exact ⟨A,hq,h,(large A hb).1.definite hd test H.units H.compact⟩

set_option maxHeartbeats 3400000 in
theorem SplitHypotheses.prescribed_rank (H : SplitHypotheses J V)
    (cp : IsCompact (V : Set (G₀).H)) (dense : DenseRange (diagonal B d))
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (hd : B.definite) (norm : B.NormTheorem)
    (onto : Function.Surjective π₀)
    {q : ℕ} [Fact q.Prime] (v : HeightOneSpectrum (𝓞 ℚ))
    (above : (q : 𝓞 ℚ) ∈ v.asIdeal) (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal)
    (split : Nonempty (Integral B v)) (good : goodDiagonal d v)
    (ar : secondArithmetic (B := B) d V v) :
    ∀ (x : Kernel.X (GroupOf (diagonal B d) V) (MonoidHom.ker π₀) (Coeff 2))
      (W : Shear.Mat (v.adicCompletion ℚ)), W.IsSymm →
      Sp.freq (secondBall split.some d J odd).d.add
        ((Kernel.adelic (Coeff 2) onto (ker_inner π₀)).comp
          (secondPlace split.some d).factor.incl) W x → W.rank ≤ 1 := by
  obtain ⟨A,hq,h,tests⟩ := H.for_rank hd q
  let r : testing d A V := ⟨v,testing_of_larger v above hq odd split good ar⟩
  exact rank_at_test (B := B) (d := d) (A := A) (J := J) (V := V) h cp dense h₁ h₂ hd norm tests onto r

end FiniteIsometries
end
end ACSP.Arithmetic
