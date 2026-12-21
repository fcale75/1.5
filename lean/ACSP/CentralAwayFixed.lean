import ACSP.AwayKernelClosure
import ACSP.DoubleCentrality
import ACSP.CentralityLocalCover

/-!
# Proposition 3.1 assuming only centrality away from the chosen place

One may use perfectness of the rational group or perfectness of all
the local groups to get density of the adelic commutator subgroup.
-/
namespace ACSP.Arithmetic
open Topology Kernel Detection
open scoped commutatorElement
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {ι R G : Type} [Group R] [Group G] [TopologicalSpace G] {L : LocalGroups ι}

theorem dense_commutator_of_rational [Group.IsPerfect R] {f : R →* G} (d : DenseRange f) :
    Dense (commutator G : Set G) := by
  apply d.mono
  rintro _ ⟨x,rfl⟩
  have m : (commutator R).map f ≤ commutator G := by
    rw [commutator_def,Subgroup.map_commutator,commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  exact m ⟨x,by rw [Group.IsPerfect.commutator_eq_top]; exact Subgroup.mem_top _,rfl⟩

theorem dense_commutator_of_local (perf : ∀ w, Group.IsPerfect (L.G w)) :
    Dense (commutator L.H : Set L.H) := by
  have h (v : ι) : (L.factor v).incl.range ≤ adelic (MonoidHom.id L.H) (commutator L.H) := by
    rw [adelic,Subgroup.map_id]
    apply le_trans _ (Subgroup.le_topologicalClosure _)
    have := perf v
    let f := (L.factor v).incl
    have m : (commutator (L.G v)).map f ≤ commutator L.H := by
      rw [commutator_def,Subgroup.map_commutator,commutator_def]
      exact Subgroup.commutator_mono le_top le_top
    rwa [Group.IsPerfect.commutator_eq_top,Subgroup.map_top] at m
  have t := factors_dense h
  rw [adelic,Subgroup.map_id] at t
  exact t

variable (ρ : R →* L.H) (U : OpenSubgroup L.H) (v : ι)
    (cp : IsCompact (U : Set L.H)) (dense : DenseRange ρ)
    (perf : Dense (commutator L.H : Set L.H)) (central : CentralAway ρ v)

include cp dense perf central in
theorem CentralAway.centrality [Group.IsPerfect (L.G v)] :
    Centrality (p ρ U).ker (p ρ U) (L.factor v).incl.range := by
  have := (L.factor v).normal
  have := factor_closed (L.factor v) (L.inclusion v) (L.projection v)
  have : Group.IsPerfect (L.factor v).incl.range := Group.IsPerfect.ofSurjective
    (f := (L.factor v).incl.rangeRestrict) (L.factor v).incl.rangeRestrict_surjective
  obtain ⟨onto,op,_⟩ := properties ρ U cp dense
  obtain ⟨W,cw,cen⟩ := central
  exact central_of_double (p ρ U) (L.factor v) (projection_continuous _ _) onto op perf
    (commutator_in_closure ρ U W _ cp cw dense cen _ (perfect_image (p ρ U) _ onto))

include cp dense perf central in
theorem CentralAway.fixed [Group.IsPerfect (L.G v)] {k : Type} [Field k]
    (x : X (GroupOf ρ U) (p ρ U).ker k)
    (hx : ∀ a : (L.factor v).incl.range,
      Kernel.adelic k (properties ρ U cp dense).1 (ker_inner (p ρ U)) a.val x = x) :
    x = 0 := by
  have := (L.factor v).normal
  have : Group.IsPerfect (L.factor v).incl.range := Group.IsPerfect.ofSurjective
    (f := (L.factor v).incl.rangeRestrict) (L.factor v).incl.rangeRestrict_surjective
  exact no_local_fixed (properties ρ U cp dense).1 (ker_inner _)
    (central.centrality ρ U v cp dense perf) x hx

end
end ACSP.Arithmetic
