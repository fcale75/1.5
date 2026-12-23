import ACSP.HurwitzPrescribedPlace

/-! # The rank at a testing place for the finite adelic quaternionic group -/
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

set_option maxHeartbeats 1700000 in
theorem rank_at_test (h : (Q₀).ComparisonAt V A)
    (cp : IsCompact (V : Set (G₀).H)) (dense : DenseRange (diagonal B d))
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (hd : B.definite) (norm : B.NormTheorem)
    (tests : definiteTests J A V)
    (onto : Function.Surjective π₀) (r : testing d A V) :
    ∀ (x : Kernel.X (GroupOf (diagonal B d) V) (MonoidHom.ker π₀) (Coeff 2))
      (W : Shear.Mat (testField r)), W.IsSymm → Sp.freq (testBall r J).d.add
      ((Kernel.adelic (Coeff 2) onto (ker_inner π₀)).comp (testFactor r).incl) W x →
      W.rank ≤ 1 := by
  exact (concreteAxis J h cp dense tests).rank_at cp dense h₁ h₂ (B.sum_norms hd norm) onto r

end FiniteIsometries
end
end ACSP.Arithmetic
