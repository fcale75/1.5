import ACSP.CentralComparison
import ACSP.ParityCuspidal

/-!
# The split case on the plane using centrality

Use the set of eligible primes itself as the indexing set. Its definition
does not involve a congruence subgroup hypothesis. The two applications
of the fixed vector criterion are supplied by central_second.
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
variable {d} {V : OpenSubgroup (groups B d).H} {J : LocalAlgebras B P}
local notation "δ" => FiniteIsometries.diagonal B d

set_option maxHeartbeats 3300000 in
theorem SplitDefinite.central_arithmetic [IsTotallyReal F] (data : SplitDefinite d J)
    (hd : B.definite) (norm : B.NormTheorem) (strong : (Q).SplitStrong) (surf : (Q).Surfaces)
    (plane : ∀ v, CentralAway (δ) v)
    (smaller : ∀ v, CentralInSubgroup (δ) (B.stabilizer d) v)
    (cp : IsCompact (V : Set (M₀).H)) (dense : DenseRange (δ))
    (pair : DenseRange (diagonal B (firstTwo d))) : SplitArithmetic (δ) V := by
  have fixed (v : Pl) : ((S).plane s).CentralAt V v := by
    have := perfect_at B d norm v
    exact (plane v).centrality _ _ _ cp dense (dense_commutator B d norm)
  constructor
  · intro ℓ _ _
    obtain ⟨_,_,h⟩ := CentralComparison.choose hd strong surf fixed ℓ 0
    exact ⟨h.setup⟩
  obtain ⟨ch,test,b,cl⟩ := data.classical
  obtain ⟨A,lt,h⟩ := CentralComparison.choose hd strong surf fixed 2 b
  obtain ⟨approx,forms,⟨R,pos,two⟩⟩ := cl A lt
  let K (r : eligible d A) := r.val.adicCompletion F
  let split (r : eligible d A) := r.property.2.1.some
  let ball (r : eligible d A) := secondBall (split r) d J r.property.1
  let E (r : eligible d A) := secondFactor (split r) d (second_inside (split r) d strong)
  have cen (r : eligible d A) := central_second (split r) (second_inside (split r) d strong)
    norm cp dense pair (plane r.val) (smaller r.val)
  have outside (r : eligible d A) (l : F →ₐ[ℚ] ℚ_[A.t]) : r.val ≠ (A.v l).prime :=
    fun e => r.property.2.2.2.2.2 ⟨l,e.symm⟩
  have compact := J.compact_normOne
  refine ⟨h.setup,P.norms.ν.ker,eligible d A,_,_,inferInstance,K,_,_,
    (fun _ => inferInstance),(fun _ => inferInstance),R.restrict (eligible d A),ball,
    J.points.normOne.range,⟨?_⟩,norm_classes J compact,
    pos.restrict (mem_cofinite.mp (AtOdd.eligible_cofinite d A)),two⟩
  refine {
    τ := (J.axis (Q) ((S).plane_standard s)).action
    ct := (J.axis (Q) ((S).plane_standard s)).continuous
    line := ?_
    comm := J.axis_commutes (Q) ((S).plane_standard s)
    i := fun l => J.firstLine d (A.v l)
    first := fun l => J.first_axis (Q) ((S).plane_standard s) (A.v l)
    E := E
    de := fun l r => ((Q).chart (A.v l)).place.disjoint (secondPlace (split r) d) (outside r l).symm
    ed := fun l r => (secondPlace (split r) d).disjoint ((Q).chart (A.v l)).place (outside r l)
    second := fun r => second_ball_axis (split r) d J r.property.1
    position := fun r => h.position (secondPlace (split r) d) r.property.2.2.2.1
    tests := ?_
    central := fun r => (cen r).1
    centralH := fun r => (cen r).2
    integral := ?_ }
  · rintro _ ⟨u,rfl⟩
    exact ⟨u,J.axis_rational (Q) ((S).plane_standard s) u⟩
  · intro l r
    have ct : Continuous (ball r).i := by
      have eq : (ball r).i = secondLine (split r) d J :=
        (local_ball (split r) d J r.property.1).choose_spec.2.1
      rw [eq]
      exact continuous_second (split r) d J
    exact (firstGL d J (A.v l)).unary_tests J.points (first_SL d J (A.v l)) compact hd ch
      (ball r) test (LocalGroups.Split.strong_of_away (approx l)) ct (forms l r) A.params
      A.large ((A.v l).axis_pair d)
  intro W hW
  filter_upwards [(Counting.cofinite_restrict (eligible d A)).eventually
    (second_small d W hW)] with r hr
  have ord : (ball r).d.O = (r.val.adicCompletionIntegers F).toSubring :=
    second_ring (split r) d J r.property.1
  have eq : (ball r).a = secondAxis (split r) d :=
    (local_ball (split r) d J r.property.1).choose_spec.2.2
  rw [ord,eq]
  exact hr (split r)

end FiniteIsometries
end
end ACSP.Arithmetic
