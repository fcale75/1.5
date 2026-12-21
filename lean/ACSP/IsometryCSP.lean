import ACSP.InvertedPerfect
import ACSP.HigherRankCSP
import ACSP.AdelicCountable
import ACSP.NormalForms

/-!
# Two proofs of the assertions about the rational group

One can start with perfectness and centrality, together with
triviality of the metaplectic kernel away from a finite place.
Alternatively take the full congruence theorem independently,
and use finite generation of the groups with one place inverted.
Neither deduction uses the other.
-/
namespace ACSP.Arithmetic
open Topology TopologicalSpace Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain
noncomputable section
variable {ι R : Type} [Group R] {L : LocalGroups ι} {ρ : R →* L.H}

/-- Centrality and the metaplectic calculation after inverting v
at one compact open level. -/
def HigherRankAt (ρ : R →* L.H) (v : ι) : Prop :=
  ∃ U : OpenSubgroup L.H, IsCompact (U : Set L.H) ∧
    @HigherRank R L.H _ _ _ _ ρ U (L.factor v).incl.range (L.factor v).normal

theorem HigherRankAt.inverted [Group.IsPerfect R]
    (dense : DenseRange ρ) (second : ∀ U : OpenSubgroup L.H, IsCompact (U : Set L.H) →
      SecondCountableTopology L.H) {v : ι} (h : HigherRankAt ρ v) : InvertedAt ρ v := by
  obtain ⟨U,cp,H⟩ := h
  have := second U cp
  have := (L.factor v).normal
  have := factor_closed (L.factor v) (L.inclusion v) (L.projection v)
  exact ⟨U,cp,H.csp ρ U _ cp dense⟩

structure PerfectAndInverted (ρ : R →* L.H) : Prop where
  perfect : Group.IsPerfect R
  inverted : ∀ v, InvertedAt ρ v

theorem PerfectAndInverted.of_finite_generation [Nonempty ι] (dense : DenseRange ρ)
    (higher : ∀ v, InvertedAt ρ v) (fg : ∀ v, GeneratedAt ρ v) : PerfectAndInverted ρ :=
  ⟨perfect_of_inverting dense higher fg,higher⟩

namespace FiniteIsometries
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {I : Type} [Fintype I] [DecidableEq I] {d : I → Fˣ}

theorem of_centrality [Nontrivial I] [CharZero D]
    (normal : CentralOrFull (B.hermitian d).group)
    (dense : DenseRange (diagonal B d)) (higher : ∀ v, HigherRankAt (diagonal B d) v) :
    PerfectAndInverted (diagonal B d) := by
  have perf := (B.isometry_normal d normal).1
  exact ⟨perf,fun v => (higher v).inverted dense (second B d)⟩

end FiniteIsometries
end
end ACSP.Arithmetic
