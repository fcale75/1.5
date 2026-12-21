import ACSP.DualRootRatios
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree

/-! # Degree zero of the root test already forces Weyl regularity -/
namespace ACSP.Picard.Sim
open LocalInertia CategoryTheory
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]

open scoped Classical
local notation "T" => Torus ℚ_[t] I
local notation "W" => weil t

theorem rootCohomologyZero.nontrivial {φ : (W) →* Torus k I}
    (h : rootCohomologyZero φ) {α : Torus k I →* kˣ} (root : DualRoot α) :
    ∃ w, α (φ w) ≠ 1 := by
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  let M := Wild.rootModule (α.comp φ)
  have z : Limits.IsZero (TopModuleCat.of k M.ρ.invariants) :=
    (h α root 0).of_iso (ContinuousCohomology.zeroIso M).symm
  by_contra! eq
  have inv : (1:k) ∈ M.ρ.invariants := by
    intro w
    change (α (φ w) : k) * 1 = 1
    rw [eq,Units.val_one,one_mul]
  let x : M.ρ.invariants := ⟨(1:k),inv⟩
  have e : x = 0 := ConcreteCategory.congr_hom (Limits.IsZero.iff_id_eq_zero _ |>.mp z) x
  exact one_ne_zero (α := k) (congrArg (fun y : M.ρ.invariants => (y.val : k)) e)

theorem rootCohomologyZero.regular [Infinite k] {η : (T) →* kˣ}
    (h : rootCohomologyZero (torusParameter η)) : RegularCharacter η := by
  apply character_regular
  intro i r j ne
  obtain ⟨w,hw⟩ := h.nontrivial (ratio_dualRoot i ne)
  exact ⟨artin t w,fun e => hw (div_eq_one.mpr e)⟩

theorem generic_iff_roots [Finite I] [Infinite k] (η : (T) →* kˣ) :
    GenericRegular η ↔ IsLocallyConstant η ∧ rootCohomologyZero (torusParameter η) := by
  rw [generic_iff_continuous]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.2.regular,h.2⟩⟩

end
end ACSP.Picard.Sim
