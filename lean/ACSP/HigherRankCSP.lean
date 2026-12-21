import ACSP.CentralKernel
import ACSP.CongruenceLevels
import ACSP.CentralAfterInverting

/-!
# The two higher-rank inputs after inverting a place

Pass to the quotient by the local factor H. Centrality of the new
congruence kernel and triviality of the new metaplectic kernel
imply the congruence subgroup property for the enlarged lattice.
-/
namespace ACSP.Arithmetic
open Topology Kernel Detection
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L] [TopologicalSpace G]
    [IsTopologicalGroup G] (ρ : R →* G) (U : OpenSubgroup G)

structure HigherRank (ρ : R →* G) (U : OpenSubgroup G) (H : Subgroup G) [H.Normal] : Prop where
  central : (p ((QuotientGroup.mk' H).comp ρ) (awayLevel U H)).ker ≤ Subgroup.center _
  trivial : Subsingleton (MeasurableMeta ((QuotientGroup.mk' H).comp ρ))

variable [SecondCountableTopology G] [TotallyDisconnectedSpace G] [Group.IsPerfect R]

theorem HigherRank.csp (H : Subgroup G) [H.Normal] [IsClosed (H : Set G)]
    (cp : IsCompact (U : Set G)) (dense : DenseRange ρ) (data : HigherRank ρ U H) :
    InvertedCSP ρ H U := by
  have := away_disconnected U H cp
  have ct : Continuous (QuotientGroup.mk' H) := QuotientGroup.continuous_mk
  exact inverted_of_trivial ρ U H cp dense
    (central_kernel_trivial _ _ (cp.image ct)
      ((QuotientGroup.mk'_surjective H).denseRange.comp dense ct) data.trivial data.central)

variable [T2Space G] [TopologicalSpace L] [Group.IsPerfect L] (v : Factor L G)

omit [SecondCountableTopology G] [TotallyDisconnectedSpace G] [Group.IsPerfect R]
    [Group.IsPerfect L] [IsTopologicalGroup G] in
theorem factor_closed (ct : Continuous v.incl) (pr : Continuous v.proj) :
    IsClosed (v.incl.range : Set G) := by
  have eq : (v.incl.range : Set G) = {x | v.incl (v.proj x) = x} := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact congrArg v.incl (v.left y),fun h => ⟨_,h⟩⟩
  rw [eq]
  exact isClosed_eq (ct.comp pr) continuous_id

theorem HigherRank.fixed (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (ct : Continuous v.incl) (pr : Continuous v.proj)
    (data : @HigherRank R G _ _ _ _ ρ U v.incl.range v.normal)
    {k : Type} [Field k] (x : X (GroupOf ρ U) (p ρ U).ker k)
    (hx : ∀ a : v.incl.range, adelic k (properties ρ U cp dense).1 (ker_inner (p ρ U)) a.val x = x) :
    x = 0 := by
  have := v.normal
  have := factor_closed v ct pr
  have : Group.IsPerfect v.incl.range := Group.IsPerfect.ofSurjective
    (f := v.incl.rangeRestrict) v.incl.rangeRestrict_surjective
  have h := data.csp ρ U _ cp dense
  exact no_local_fixed (properties ρ U cp dense).1 (ker_inner _)
    (central_after_inverting ρ U v cp dense h) x hx

end
end ACSP.Arithmetic
