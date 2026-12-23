import ACSP.HurwitzPrescribedRank
import ACSP.HurwitzChartComparison

/-! # From the split case of the paper to the finite comparison over Q -/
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

open ACSP.Hurwitz.FiniteModel
variable {q : ℕ} [Fact q.Prime] {Z W : Type} [Group Z] [Group W] [TopologicalSpace W]
    [T2Space W] {N : Subgroup Hurwitz.Words.H} [N.Normal]
    {R : Hurwitz.LevelSpace.Reduction N Z} {C : CentralQuotient (ZMod q) Z}
    {lift : Hurwitz.Arithmetic.LinearLift R C}
    (M : Hurwitz.Arithmetic.AdelicLevel lift (diagonal B d) V W)

set_option maxHeartbeats 3800000 in
theorem hurwitz_comparison (H : SplitHypotheses J V)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (hd : B.definite) (norm : B.NormTheorem)
    (v : HeightOneSpectrum (𝓞 ℚ)) (above : (q : 𝓞 ℚ) ∈ v.asIdeal)
    (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal) (split : Nonempty (Integral B v))
    (good : goodDiagonal d v) (ar : secondArithmetic (B := B) d V v)
    (e : ℚ_[q] ≃+* v.adicCompletion ℚ) (ct : Continuous e.symm)
    (charts : Hurwitz.RankTransfer.Compatible e M.place.incl
      (secondPlace split.some d).factor.incl)
    (oq : Odd q) (classes : TwoClasses q) (T : Formulas (ZMod q) (Coeff 2)) :
    Coordinates C T (other T) (onLevel R (Coeff 2)) := by
  have inv : InvertedCSP (diagonal B d) (secondPlace split.some d).factor.incl.range V := by
    rw [(secondPlace split.some d).range]
    exact ar.1
  exact M.comparison_of_chart (secondPlace split.some d).factor e charts
    (secondBall split.some d J odd).d
    (H.prescribed_rank M.cp M.dense h₁ h₂ hd norm M.onto v above odd split good ar)
    ct inv oq classes T

end FiniteIsometries
end
end ACSP.Arithmetic
