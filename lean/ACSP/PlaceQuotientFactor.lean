import ACSP.QuotientTensorFactor
import ACSP.FiniteProjection
import ACSP.AdelicFactor
import ACSP.AdelicBox

/-! # The local quotient in arbitrary coordinates on an adelic factor -/
namespace ACSP.LocalGroups.Place
open Filter Topology Weil Detection Picard ClassSet
noncomputable section
variable {ι G K X : Type} [Group G] [TopologicalSpace G] [Field K] [CharZero K]
    [IsAlgClosed K] [AddCommGroup X] [Module K X] {L : LocalGroups ι}
    (v : Place L G) (π : L.H →* X ≃ₗ[K] X)

theorem local_quotient (sm : Smooth π) (ad : Admissible π)
    (irr : ∀ Z, Stable π Z → Z ≠ ⊥ → Z = ⊤) {x : X} (nx : x ≠ 0)
    (Q : SimpleQuotient (π.comp v.factor.incl) x) :
    Smooth Q.σ ∧ Admissible Q.σ ∧ IsTensorFactor v.factor π Q.σ := by
  let e := v.chart.toHomeomorph
  have : IsTopologicalGroup G := e.isInducing.isTopologicalGroup v.chart
  have : T2Space G := e.isEmbedding.t2Space
  have : TotallyDisconnectedSpace G := ⟨isTotallyDisconnected_of_image
    e.continuous.continuousOn e.injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have : LocallyCompactSpace (L.G v.v) := L.locally_compact v.v
  have : LocallyCompactSpace G := e.isClosedEmbedding.locallyCompactSpace
  let box : L.Box := ⟨L.K,fun i => isCompact_iff_compactSpace.mpr (L.compact i),
    Eventually.of_forall (fun _ => rfl)⟩
  have : LocallyCompactSpace L.H := box.level_compact.locallyCompactSpace_of_mem_nhds_of_group
    (box.level.isOpen.mem_nhds box.level.one_mem)
  have h : ∀ᶠ g in 𝓝 (1 : G), π (v.factor.incl g) x = x := by
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      ((sm x).comp_continuous v.inc) 1] with g hg
    exact hg.trans (by simp)
  obtain ⟨U,cp,fix⟩ := compact_level h
  exact quotient_tensor_factor v.factor π v.inc sm irr (U := U) cp (fun g hg => fix hg)
    nx v.pr ad Q

end
end ACSP.LocalGroups.Place
