import ACSP.ParitySatake
import ACSP.SplitCuspidalParity
import ACSP.HamiltonPrime

/-! # A second-place test without any condition on the diagonal coefficients -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open Topology Filter OddDivision
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D]
    [StarRing D] [Algebra F D] {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {σ : F →+* ℝ} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
local notation "Q₀" => IsometryFactors.actions (factors B d) (standard B d)
local notation "δ₀" => diagonal B d

open HamiltonSplit AmbientPlane.LocalActions LocalGroups ClassSet Matrix
open TwoLines FiniteIdeles Auxiliary
set_option maxHeartbeats 6100000

omit [IsTotallyReal F] in
theorem SplitConductors.single_test (hd : B.definite) (law : B.NormTheorem)
    (h : SplitConductors d J) (v : OddPlace F) (c : Nonempty (Integral B v.val)) :
    ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t → ∀ l, (A.v l).prime ≠ v.val →
      (firstGL d J (A.v l)).classicalAt J.points (secondBall c.some d J v.property)
        (J.firstLine d (A.v l)) := by
  have good : ∀ᶠ w in cofinite, Nonempty (Standard L w (P.norms.n w)) ∧ AwayFromTwo w :=
    P.ordinary.and (FiniteIdeles.support ((data F).δ (Units.mk0 (2:F) two_ne_zero)))
  obtain ⟨b,hb⟩ := cofinite_above (B := B) good
  refine ⟨b,?_⟩
  intro A gt l ne
  obtain ⟨std,odd⟩ := hb A.t gt (A.v l)
  obtain ⟨ι,attach⟩ := h v.val ⟨v.property,c⟩
  have t : SplitNewvectorGalois J ι (firstGL d J (A.v l)) (secondGL c.some d J) :=
    SatakeConductor.newvector J ι (secondGL c.some d J) hd law
    (firstGL d J (A.v l)) std ne odd attach
  let q := secondBall c.some d J v.property
  obtain ⟨nz,lt⟩ := ball_bound q
  have fac : SplitFactorGalois J ι (firstGL d J (A.v l)) (secondGL c.some d J) q.d.O q.m :=
    LocalGroups.SplitNewvectorGalois.factors J ι (firstGL d J (A.v l))
    (secondGL c.some d J) (O := q.d.O) (m := q.m)
    v.property (small_below v.val) q.base.integral.bounded nz lt t
  have forms : (firstGL d J (A.v l)).CuspidalAt (QuadraticForms.quadraticReciprocity F)
      J.points.diagonal.range (secondGL c.some d J).toPlace GeneralLinearGroup.det
      (Sp.Line.principalGL q.d.O q.m) :=
    LocalGroups.SplitFactorGalois.cuspidal J ι _ _ _ _ hd law v.property fac
  apply LocalGroups.Split.classical_of_cuspidal (r := secondGL c.some d J) J.points (first_SL d J (A.v l))
    J.compact_normOne hd q law P.ordinary ne.symm _ v.prime v.odd v.over forms
  intro g
  have eq := (local_ball c.some d J v.property).choose_spec.2.1
  unfold q secondBall
  rw [eq,second_SL]

end
end ACSP.Arithmetic.FiniteIsometries
