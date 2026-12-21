import ACSP.FiniteCharacterOrbits
import ACSP.CentralStabilizer

/-! # Finite character orbits after removing a closed local factor

The ambient adelic group can be the closure of a rational subgroup.
Only density of its commutator subgroup is used. -/
namespace ACSP.Arithmetic
open Topology Kernel Detection
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]

def FiniteOrbitsModulo (ρ : R →* G) (H : Subgroup G) : Prop :=
  ∃ _ : H.Normal, ∃ W : OpenSubgroup G, IsCompact (W : Set G) ∧
    FinitePrimeOrbits (p ((QuotientGroup.mk' H).comp ρ) (awayLevel W H))

def FiniteAbModulo (ρ : R →* G) (H : Subgroup G) : Prop :=
  ∃ _ : H.Normal, ∃ W : OpenSubgroup G, IsCompact (W : Set G) ∧
    Finite (Ab (p ((QuotientGroup.mk' H).comp ρ) (awayLevel W H)).ker)

variable {ρ : R →* G} {H : Subgroup G}
    (small : ∀ {A : Type} [Group A] [Finite A] (f : G →* A),
      IsClosed (f.ker : Set G) → ∀ x, f x = 1)

include small in
omit [T2Space G] in
theorem FiniteAbModulo.orbits (dense : DenseRange ρ) (cl : IsClosed (H : Set G))
    (h : FiniteAbModulo ρ H) : FiniteOrbitsModulo ρ H := by
  obtain ⟨n,W,cw,fin⟩ := h
  have := away_disconnected W H cw
  let q := QuotientGroup.mk' H
  have cq : Continuous q := QuotientGroup.continuous_mk
  have onto := QuotientGroup.mk'_surjective H
  have d : DenseRange (q.comp ρ) := onto.denseRange.comp dense cq
  obtain ⟨surj,op,_⟩ := properties (q.comp ρ) (awayLevel W H) (cw.image cq) d
  refine ⟨n,W,cw,TrivialAbAction.finite_orbits _ (finite_ab_action _ surj op ?_ fin)⟩
  intro A _ _ f closed x
  obtain ⟨y,rfl⟩ := onto x
  exact small (f.comp q) (closed.preimage cq) y

omit [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem dense_quotient_commutator [H.Normal] (perf : Dense (commutator G : Set G)) :
    Dense (commutator (G ⧸ H) : Set (G ⧸ H)) := by
  let q := QuotientGroup.mk' H
  have m : (commutator G).map q ≤ commutator (G ⧸ H) := by
    rw [commutator_def,Subgroup.map_commutator,commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  have ct : Continuous q := QuotientGroup.continuous_mk
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective H x
  exact closure_minimal (show (commutator G : Set G) ⊆
    q ⁻¹' closure (commutator (G ⧸ H) : Set (G ⧸ H)) from
    fun a ha => subset_closure (m ⟨a,ha,rfl⟩)) (isClosed_closure.preimage ct) (perf y)

include small in
theorem FiniteOrbitsModulo.centrality [Group.IsPerfect L] (U : OpenSubgroup G)
    (v : Factor L G) (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (perf : Dense (commutator G : Set G)) (cl : IsClosed (v.incl.range : Set G))
    (h : FiniteOrbitsModulo ρ v.incl.range) :
    Centrality (p ρ U).ker (p ρ U) v.incl.range := by
  obtain ⟨n,W,cw,fin⟩ := h
  let H := v.incl.range
  have := away_disconnected W H cw
  let q := QuotientGroup.mk' H
  have cq : Continuous q := QuotientGroup.continuous_mk
  have onto := QuotientGroup.mk'_surjective H
  have d : DenseRange (q.comp ρ) := onto.denseRange.comp dense cq
  obtain ⟨surj,op,_⟩ := properties (q.comp ρ) (awayLevel W H) (cw.image cq) d
  have := compact_kernel (q.comp ρ) (awayLevel W H) (cw.image cq)
  have := open_basis (p (q.comp ρ) (awayLevel W H)).ker
  have cen := FinitePrimeOrbits.trivial_action _ surj op (by
    intro A _ _ f closed x
    obtain ⟨y,rfl⟩ := onto x
    exact small (f.comp q) (closed.preimage cq) y) (dense_quotient_commutator perf) fin
  have : Group.IsPerfect v.incl.range := Group.IsPerfect.ofSurjective
    (f := v.incl.rangeRestrict) v.incl.rangeRestrict_surjective
  obtain ⟨full,opened,_⟩ := properties ρ U cp dense
  exact central_of_double (p ρ U) v (projection_continuous _ _) full opened perf
    (inverted_ab_commutator ρ U W _ cp cw dense cen)

end
end ACSP.Arithmetic
