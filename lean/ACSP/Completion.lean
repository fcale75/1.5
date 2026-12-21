import ACSP.Discrete
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-!
# The canonical profinite completion has the required neighborhoods
-/
namespace ACSP.Levels
open ProfiniteGrp.ProfiniteCompletion

variable (Γ : Type*) [Group Γ]

noncomputable abbrev Hat := ↥(completion (GrpCat.of Γ))

noncomputable def inclusion : Γ →* Hat Γ := (eta (GrpCat.of Γ)).hom

theorem inclusion_dense : DenseRange (inclusion Γ) := denseRange (GrpCat.of Γ)

set_option backward.isDefEq.respectTransparency false in
theorem inclusion_cofinal : Cofinal (inclusion Γ) := by
  intro H fin
  let M : FiniteIndexNormalSubgroup Γ := { toSubgroup := H.normalCore }
  let π : Hat Γ →* Γ ⧸ M.toSubgroup := {
    toFun x := x.val M
    map_one' := rfl
    map_mul' _ _ := rfl }
  have op : IsOpen (π.ker : Set (Hat Γ)) := by
    let T := (diagram (GrpCat.of Γ)).obj M
    have dT : DiscreteTopology T := ⟨rfl⟩
    have c : Continuous (fun x : Hat Γ => (x.val M : T)) :=
      (continuous_apply M).comp continuous_subtype_val
    exact (isOpen_discrete ({1} : Set T)).preimage c
  let N : OpenNormalSubgroup (Hat Γ) := {toSubgroup := π.ker, isOpen' := op}
  refine ⟨N,fun x hx => H.normalCore_le ?_⟩
  exact (QuotientGroup.eq_one_iff (N := H.normalCore) x).mp hx

end ACSP.Levels
