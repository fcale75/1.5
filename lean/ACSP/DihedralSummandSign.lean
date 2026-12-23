import ACSP.DihedralSummandCharacter
import ACSP.DihedralMeetingObstruction

/-! # The summand lemma

The plane may vary with the summand, and the auxiliary arithmetic
group may vary with the pair of subspaces. Uniqueness in the original
group gives the same sign for all these choices.
-/
namespace ACSP.Arithmetic.Dihedral
open Kernel Topology Hermitian Hermitian.Trace
attribute [local instance] Kernel.conjugation
noncomputable section
variable {R G T A : Type} [Group R] [Group G] [Group T] [Group A]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A] [IsTopologicalGroup A]
    {ρ : R →* G} {U : OpenSubgroup G} {σ : T →* A} {V : OpenSubgroup A} {η : G →* A}

def arithmeticGenerator [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    [Group.IsPerfect R] (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (size : Nat.card (MeasurableMeta ρ) = 2) :
    CircleGenerator (GroupOf ρ U) (p ρ U).ker :=
  CircleGenerator.of_two (circle_order ρ U cp dense (continuous_order ρ U cp size))

namespace ArithmeticLift
variable (w : ArithmeticLift ρ U σ V η)
    (d : CircleGenerator (GroupOf ρ U) (p ρ U).ker)
    (e : CircleGenerator (GroupOf σ V) (p σ V).ker)
    [T2Space G] [T2Space A] [TotallyDisconnectedSpace A] [SecondCountableTopology A]
    [Group.IsPerfect T] (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (cv : IsCompact (V : Set A)) (full : DenseRange σ)

include cp dense cv full in
theorem restrict_sign {S : Subgroup R} (plane : PlaneIn ρ σ η S) :
    (∀ x, e.sign (w.onKer x) = d.sign x) ∧ ∃ x ∈ inside ρ U S, d.sign x = -1 := by
  obtain ⟨z,hz,ne⟩ := w.survives cp dense cv full e.ne plane
  have eq := d.unique (w.pull e.f) (fun h => ne (congrFun h z))
  have val (x) : e.f.val (w.onKer x) = d.f.val x := congrFun eq x
  exact ⟨fun x => congrArg CircleGenerator.unitOf (val x),
    z,hz,d.minus (fun h => ne ((val z).trans h))⟩

variable {D W F : Type} [DivisionRing D] [StarRing D] [AddCommGroup W] [Module D W]
    [Field F] [Algebra F D] {H : Form D W} {τ : F →+* ℝ}
    {δ : H.group →* G}

include cv full e in
theorem summands (w : ArithmeticLift δ U σ V η)
    (d : CircleGenerator (GroupOf δ U) (p δ U).ker)
    (cp : IsCompact (U : Set G)) (dense : DenseRange δ)
    (planes : ∀ L, RationalSpace H τ L → PlaneIn δ σ η (fixingSpace H L)) :
    SummandSign H δ U τ d.sign := by
  intro L hL
  exact (w.restrict_sign d e cp dense cv full (planes L hL)).2

end ArithmeticLift
end
end ACSP.Arithmetic.Dihedral
