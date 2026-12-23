import ACSP.OddTowerSingleTest
import ACSP.HurwitzCentralAxes

/-! # Keeping a single prescribed split place in the restriction argument -/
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


open FiniteIdeles
set_option maxHeartbeats 6000000 in
theorem SplitConductors.one_axis [IsTotallyReal F] (data : SplitConductors d J)
    (hd : B.definite) (norm : B.NormTheorem) (strong : (Q).SplitStrong) (surf : (Q).Surfaces)
    (plane : ∀ v, CentralAway (δ) v)
    (smaller : ∀ v, CentralInSubgroup (δ) (B.stabilizer d) v)
    (cp : IsCompact (V : Set (M₀).H)) (dense : DenseRange (δ))
    (pair : DenseRange (diagonal B (firstTwo d)))
    (w : OddPlace F) (sp : Nonempty (Integral B w.val)) :
    ∃ (A : AuxiliaryPrimes B 2) (h : CentralComparison.Data (Q) V A)
      (axes : AxisSetup h.setup
        (fun _ : Unit => secondBall sp.some d J w.property) J.points.normOne.range),
      (axes.E ()).incl = (secondPlace sp.some d).factor.incl := by
  have fixed (v : Pl) : ((S).plane s).CentralAt V v := by
    have := perfect_at B d norm v
    exact (plane v).centrality _ _ _ cp dense (dense_commutator B d norm)
  obtain ⟨b,cl⟩ := data.single_test hd norm w sp
  obtain ⟨A,lt,h⟩ := CentralComparison.choose hd strong surf fixed 2 (max w.p b)
  obtain ⟨gt,hb⟩ := max_lt_iff.mp lt
  have : Fact w.p.Prime := ⟨w.prime⟩
  have outside (l : F →ₐ[ℚ] ℚ_[A.t]) : (A.v l).prime ≠ w.val :=
    EmbeddingPrime.away (A.v l).σ w.over gt.ne'
  have away : w.val ≠ A.w.prime :=
    (EmbeddingPrime.away A.w.σ w.over (gt.trans A.tm).ne').symm
  let ball := secondBall sp.some d J w.property
  have cen := central_second sp.some (second_inside sp.some d strong)
    norm cp dense pair (plane w.val) (smaller w.val)
  refine ⟨A,h,{
    τ := (J.axis (Q) ((S).plane_standard s)).action
    ct := (J.axis (Q) ((S).plane_standard s)).continuous
    line := ?_
    comm := J.axis_commutes (Q) ((S).plane_standard s)
    i := fun l => J.firstLine d (A.v l)
    first := fun l => J.first_axis (Q) ((S).plane_standard s) (A.v l)
    E := fun _ => secondFactor sp.some d (second_inside sp.some d strong)
    de := fun l _ => ((Q).chart (A.v l)).place.disjoint (secondPlace sp.some d) (outside l)
    ed := fun l _ => (secondPlace sp.some d).disjoint ((Q).chart (A.v l)).place (outside l).symm
    second := fun _ => second_ball_axis sp.some d J w.property
    position := fun _ => h.position (secondPlace sp.some d) away
    tests := ?_
    central := fun _ => cen.1
    centralH := fun _ => cen.2
    integral := ?_ },rfl⟩
  · rintro _ ⟨u,rfl⟩
    exact ⟨u,J.axis_rational (Q) ((S).plane_standard s) u⟩
  · intro l _
    have ct : Continuous ball.i := by
      have eq : ball.i = secondLine sp.some d J :=
        (local_ball sp.some d J w.property).choose_spec.2.1
      rw [eq]
      exact continuous_second sp.some d J
    let C := (QuadraticForms.quadraticReciprocity F).toFrobeniusPlaces
    exact (firstGL d J (A.v l)).unary_tests J.points (first_SL d J (A.v l)) J.compact_normOne
      hd C.chevalley ball C.tests (LocalGroups.Split.strong_of_away
        (J.strong_away (firstGL d J (A.v l)))) ct (cl A hb l (outside l)) A.params
      A.large ((A.v l).axis_pair d)
  intro W _
  exact Set.toFinite _

end FiniteIsometries
end
end ACSP.Arithmetic
