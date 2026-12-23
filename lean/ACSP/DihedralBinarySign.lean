import ACSP.DihedralBinaryRoot
import ACSP.DegreeOneEmbeddings

/-! # The invariant character on every summand of positive dimension

The same binary group works for all summands. A single split prime
suffices. In particular this step is independent of the trace group.
-/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.Trace Hermitian.QuaternionModel Module Kernel Topology Sp
open NumberField IsDedekindDomain
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F D V : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [CharZero D] [AddCommGroup V] [Module D V] [FiniteDimensional D V]
    {B : QuaternionModel F D} {H : Form D V} {σ : F →+* ℝ} {u : V} {a : F}
    (sig : Signature H σ u a) (norm : B.NormTheorem) {m : ℕ} (dim : 3 + m = finrank D V)
local notation "L" => FiniteIsometries.groups B (sig.diagonal m)
local notation "δ" => isometryDiagonal sig norm dim

omit [CharZero D] in
theorem summands_of_binary (defi : B.definite)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ρ : H.group →* G} {U : OpenSubgroup G}
    (d : CircleGenerator (GroupOf ρ U) (p ρ U).ker)
    (neg : ∃ x ∈ inside ρ U (binaryEmbedding sig norm dim).range, d.sign x = -1) :
    SummandSign H ρ U σ d.sign := by
  intro J hJ
  obtain ⟨c,hc⟩ := conjugate_binary sig norm dim defi hJ
  obtain ⟨x,hx,eq⟩ := neg
  exact ⟨j ρ U c • x,conjugate_inside c hc x hx,(d.invariant _ _).trans eq⟩

set_option maxHeartbeats 1700000 in
theorem summand_sign [Group.IsPerfect H.group] (defi : B.definite) (dense : DenseRange (δ)) {U : OpenSubgroup (L).H}
    (cp : IsCompact (U : Set (L).H)) (d : CircleGenerator (GroupOf (δ) U) (p (δ) U).ker)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t]) (away : TrivialAway (δ) x.prime) :
    SummandSign H (δ) U σ d.sign := by
  have : SecondCountableTopology (L).H := FiniteIsometries.second B (sig.diagonal m) U cp
  let w : ArithmeticLift (δ) U (δ) U (MonoidHom.id (L).H) :=
    ⟨MonoidHom.id _,continuous_id,fun _ => rfl⟩
  exact summands_of_binary sig norm dim defi d
    (w.restrict_sign d d cp dense cp dense (binary_plane sig norm dim x away)).2

end
end ACSP.Arithmetic.Dihedral
