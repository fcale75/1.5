import ACSP.ComponentLevel
import ACSP.Discrete

/-! # Extending a character continuous for one local topology -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open Topology
noncomputable section

theorem extend_residue {Γ G A : Type} [Group Γ] [Group G] [Group A] [TopologicalSpace A]
    [TopologicalSpace G] [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [CompactSpace G]
    (d : Γ →* G) (dense : DenseRange d) (χ : Γ →* A)
    (U : Set G) (op : IsOpen U) (one : 1 ∈ U) (kill : ∀ g, d g ∈ U → χ g = 1) :
    ∃ f : G →* A, Continuous f ∧ ∀ g, f (d g) = χ g := by
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op one
  let M := N.toOpenSubgroup.toSubgroup
  have : M.Normal := N.isNormal'
  have : DiscreteTopology (G ⧸ M) := QuotientGroup.discreteTopology N.toOpenSubgroup.isOpen
  let π := QuotientGroup.mk' M
  let r := π.comp d
  have ct : Continuous π := QuotientGroup.continuous_mk
  have onto : Function.Surjective r := by
    intro y
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective M y
    exact dense.exists_mem_open ((isOpen_discrete ({y} : Set (G ⧸ M))).preimage ct) ⟨x,hx⟩
  have ker : r.ker ≤ χ.ker := by
    intro g hg
    have h : π (d g) = 1 := hg
    exact kill g (sub ((QuotientGroup.eq_one_iff _).mp h))
  let φ := r.liftOfSurjective onto ⟨χ,ker⟩
  refine ⟨φ.comp π,(show Continuous φ from continuous_of_discreteTopology).comp ct,fun g => ?_⟩
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv onto) ⟨χ,ker⟩ g

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
