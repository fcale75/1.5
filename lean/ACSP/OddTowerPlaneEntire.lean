import ACSP.OddTowerPlaneRank
import ACSP.OddTowerCoordinates

/-! # The full space of characters at an odd split place of the quaternionic plane -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D] [StarRing D] [Algebra F D] [CharZero D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L}
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
namespace FiniteIsometries
open AmbientPlane.LocalActions ClassSet
variable {d : Fin 3 → Fˣ} {V : OpenSubgroup (groups B d).H} {A : AuxiliaryPrimes B 2}
    {J : LocalAlgebras B P}
local notation "Q₀" => IsometryFactors.actions (factors B d) (standard B d)
local notation "G₀" => groups B d
local notation "π₀" => p (diagonal B d) V


set_option maxHeartbeats 6800000 in
theorem SplitDefinite.plane_entire (data : SplitDefinite d J)
    (strong : (Q₀).SplitStrong) (surf : (Q₀).Surfaces)
    (plane : ∀ w, CentralAway (diagonal B d) w)
    (smaller : ∀ w, CentralInSubgroup (diagonal B d) (B.stabilizer d) w)
    (pair : DenseRange (diagonal B (firstTwo d)))
    (cp : IsCompact (V : Set (G₀).H)) (dense : DenseRange (diagonal B d))
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (hd : B.definite) (norm : B.NormTheorem)
    (onto : Function.Surjective π₀)
    {q : ℕ} [Fact q.Prime] (v : HeightOneSpectrum (𝓞 F))
    (above : (q : 𝓞 F) ∈ v.asIdeal) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (split : Nonempty (Integral B v)) (good : goodDiagonal d v) :
    let z := secondPlace split.some d
    let C := secondBall split.some d J odd
    ∃ base : Sp.Parameter.Base (v.adicCompletionIntegers F).toSubring C.ψ,
      ∃ I : Type, Nonempty (Weil.Coordinates
        (V := Kernel.X (GroupOf (diagonal B d) V) (MonoidHom.ker π₀) (Coeff 2)) I
        ((Kernel.adelic (Coeff 2) onto (ker_inner π₀)).comp z.factor.incl)
        (base.action (0 : Fin 3))) := by
  intro z C
  have base : Sp.Parameter.Base (v.adicCompletionIntegers F).toSubring C.ψ := by
    rw [← second_ring split.some d J odd]
    exact C.base
  have cen := (central_second split.some (second_inside split.some d strong) norm
    cp dense pair (plane v) (smaller v)).1
  refine ⟨base,Sp.Parameter.Depth.level_coordinates base z.factor cp dense onto
    (v.adicCompletionIntegers F).mem_or_inv_mem z.inc cen ?_⟩
  exact data.rank_at_odd_place strong surf plane smaller pair cp dense h₁ h₂ hd norm
    onto v above odd split good

end FiniteIsometries
end
end ACSP.Arithmetic
