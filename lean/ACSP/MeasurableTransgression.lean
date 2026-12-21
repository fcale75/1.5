import ACSP.ArithmeticTransgression
import ACSP.BorelMetaplectic

/-!
# Invariant characters and the measurable metaplectic kernel

Use Borel cocycles with the group identity everywhere, modulo Borel
coboundaries. No cohomology of the arithmetic completion occurs in
the assumptions.
-/
namespace ACSP.Arithmetic
open Kernel Topology
attribute [local instance] Kernel.conjugation
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G] [Group.IsPerfect R]
    (ρ : R →* G) (U : OpenSubgroup G)

def measurable_transgression (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (size : Nat.card (MeasurableMeta ρ) = 2) :
    Transgression (p ρ U) (MeasurableMeta ρ) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have := cp.locallyCompactSpace_of_mem_nhds_of_group (U.isOpen.mem_nhds U.one_mem)
  let t := transgression ρ U cp dense (continuous_order ρ U cp size)
  exact ⟨fun f => Kernel.comparison ρ (t.δ f),(comparison_surjective ρ U cp size).comp t.onto,
    fun f g e => t.fiber f g (comparison_injective ρ e)⟩

theorem invariant_count (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (size : Nat.card (MeasurableMeta ρ) = 2) :
    (circleCharacters (GroupOf ρ U) (p ρ U).ker).ncard = 2 :=
  (measurable_transgression ρ U cp dense size).count (j ρ U) (rational_dense _ _) size

end
end ACSP.Arithmetic
