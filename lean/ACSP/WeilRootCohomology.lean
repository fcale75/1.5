import ACSP.ContinuousRootCriterion
import ACSP.WeilCompactOpen
import ACSP.RegularToralParameter

/-! # Genericity on the split torus in terms of continuous Weil cohomology -/
namespace ACSP.Picard.Sim
open LocalInertia CategoryTheory
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]

/-- The root lines have discrete coefficients. Cohomology here is mathlib's
homology of the homogeneous continuous resolution of a topological representation. -/
def rootCohomologyZero (r : weil t →* Torus k I) : Prop :=
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  ∀ α, DualRoot α → ∀ n : ℕ,
    Limits.IsZero (continuousCohomology n (Wild.rootModule (α.comp r)))

theorem rootCohomologyZero_iff (r : weil t →* Torus k I) :
    rootCohomologyZero r ↔ ∀ α, DualRoot α → Wild.Acyclic (α.comp r) := by
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  let : LocallyCompactSpace (weil t) := weil_locallyCompact
  exact forall_congr' fun α => forall_congr' fun _ => (Wild.acyclic_iff_continuous _).symm

theorem generic_iff_continuous [Finite I] (η : Torus ℚ_[t] I →* kˣ) :
    GenericRegular η ↔ IsLocallyConstant η ∧ RegularCharacter η ∧
      rootCohomologyZero (torusParameter η) := by
  rw [rootCohomologyZero_iff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,torusParameter_smooth h.1,h.2⟩⟩

end
end ACSP.Picard.Sim
