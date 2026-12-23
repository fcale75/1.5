import ACSP.DepthAway
import ACSP.OddTowerPlaneRank
import ACSP.LocalFromAxis

/-! # The principal towers for the quaternionic plane over a totally real field at a split odd place

The initial compact open is arbitrary away from the chosen place.
Use the prescribed-place rank theorem with the new initial level.
-/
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



variable {v : HeightOneSpectrum (𝓞 F)}
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => ValuationSubring.toSubring (v.adicCompletionIntegers F)

def planeTower (cp : IsCompact (V : Set (G₀).H)) (dense : DenseRange (diagonal B d))
    (c : Integral B v) :=
  let z := secondPlace c d
  let _ : CompactSpace (Oᵥ) := FiniteIdeles.local_compact v
  let int : Sp.Parameter.Integral (Oᵥ) :=
    Balls.Local.integral (v.adicCompletionIntegers F).mem_or_inv_mem
  Sp.Parameter.Depth.atPlace z.factor z.inc z.pr int V cp dense

set_option maxHeartbeats 7900000 in
theorem SplitDefinite.plane_counts (data : SplitDefinite d J)
    (strong : (Q₀).SplitStrong) (surf : (Q₀).Surfaces)
    (plane : ∀ w, CentralAway (diagonal B d) w)
    (smaller : ∀ w, CentralInSubgroup (diagonal B d) (B.stabilizer d) w)
    (pair : DenseRange (diagonal B (firstTwo d)))
    (cp : IsCompact (V : Set (G₀).H)) (dense : DenseRange (diagonal B d))
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (hd : B.definite) (norm : B.NormTheorem)
    (gen : Generated (diagonal B d))
    {q : ℕ} [Fact q.Prime] (above : (q : 𝓞 F) ∈ v.asIdeal)
    (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (split : Nonempty (Integral B v)) (good : goodDiagonal d v)
    {π : (Kᵥ)ˣ} (uniform : Valued.v π.val = WithZero.exp (-1 : ℤ)) :
    Sp.Parameter.Depth.Formula v uniform (planeTower cp dense split.some) (Coeff 2) := by
  let T := planeTower cp dense split.some
  let C := secondBall split.some d J odd
  have base : Sp.Parameter.Base (Oᵥ) C.ψ := by
    rw [← second_ring split.some d J odd]
    exact C.base
  have cen := (central_second split.some (second_inside split.some d strong) norm
    T.compact dense pair (plane v) (smaller v)).1
  apply Sp.Parameter.Depth.from_generated v base uniform T gen (secondPlace split.some d).inc cen
  exact data.rank_at_odd_place strong surf plane smaller pair T.compact dense h₁ h₂ hd norm
    T.whole_onto v above odd split good

end FiniteIsometries
end
end ACSP.Arithmetic

