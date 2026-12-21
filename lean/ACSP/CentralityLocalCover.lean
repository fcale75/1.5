import ACSP.MetaplecticLocalCover
import ACSP.IsometryCSP

/-! # Centrality and the restriction of a global class at the inverted place -/
namespace ACSP.Arithmetic
open Topology Kernel
noncomputable section
variable {ι R : Type} [Group R] {N : LocalGroups ι} (ρ : R →* N.H) (v : ι)

def CentralAway (ρ : R →* N.H) (v : ι) : Prop :=
  letI := (N.factor v).normal
  let H := (N.factor v).incl.range
  ∃ U : OpenSubgroup N.H, IsCompact (U : Set N.H) ∧
    (p ((QuotientGroup.mk' H).comp ρ) (awayLevel U H)).ker ≤ Subgroup.center _

theorem higher_of_restriction (central : CentralAway ρ v)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (det : ∃ z : MeasurableMeta ρ, toLocal ρ (N.factor v) (N.inclusion v) z ≠ 0) :
    HigherRankAt ρ v := by
  obtain ⟨U,cp,h⟩ := central
  obtain ⟨z,nz⟩ := det
  have := (N.factor v).normal
  exact ⟨U,cp,h,away_trivial ρ (N.factor v) (N.inclusion v) (N.projection v) size z nz⟩

theorem higher_iff_restriction [Group.IsPerfect (N.G v)]
    (size : Nat.card (MeasurableMeta ρ) = 2) :
    HigherRankAt ρ v ↔ CentralAway ρ v ∧
      ∃ z : MeasurableMeta ρ, toLocal ρ (N.factor v) (N.inclusion v) z ≠ 0 := by
  refine ⟨?_,fun h => higher_of_restriction ρ v h.1 size h.2⟩
  rintro ⟨U,cp,h⟩
  have := (N.factor v).normal
  obtain ⟨x,nx,_⟩ := (Nat.card_eq_two_iff' 0).mp size
  refine ⟨⟨U,cp,h.central⟩,x,fun eq => nx ?_⟩
  exact toLocal_injective ρ (N.factor v) (N.inclusion v) (N.projection v) h.trivial
    (eq.trans (map_zero _).symm)

theorem higher_of_local_cover [Group.IsPerfect (N.G v)] [SecondCountableTopology N.H]
    (central : CentralAway ρ v) (size : Nat.card (MeasurableMeta ρ) = 2)
    {E D : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [TotallyDisconnectedSpace E] [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    {p : E →* N.H} [CompactSpace p.ker] (cen : p.ker ≤ Subgroup.center E)
    (j : R →* E) (eq : ∀ r, p (j r) = ρ r)
    (ct : Continuous p) (op : IsOpenMap p) (onto : Function.Surjective p)
    (U : OpenSubgroup E) (cp : IsCompact (U : Set E))
    {q : D →* N.G v} {σ : D} (cover : Cover.DoubleCover q σ)
    (i : D →* E) (ci : Continuous i) (square : ∀ x, p (i x) = (N.factor v).incl (q x))
    (ne : i σ ≠ 1) : HigherRankAt ρ v := by
  have k : IsCompact (N.K v : Set (N.G v)) := isCompact_iff_compactSpace.mpr (N.compact v)
  have := k.locallyCompactSpace_of_mem_nhds_of_group ((N.K v).isOpen.mem_nhds (N.K v).one_mem)
  exact higher_of_restriction ρ v central size
    (local_cover_class (N.factor v) (N.inclusion v) cover i ci square cen j eq ct op onto U cp ne)

end
end ACSP.Arithmetic
