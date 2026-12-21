import ACSP.TwoLevelCommutators

/-! # Recovering a finite action from its values on a dense subgroup -/
namespace ACSP.Arithmetic.Dihedral.Cyclic
open Topology
noncomputable section

variable {R G H : Type} [Group R] [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [Finite H]

theorem extend_finite {j : R →* G} (dense : DenseRange j) (f : R →* H)
    (U : H → Set G) (cl : ∀ h, IsClosed (U h))
    (disjoint : ∀ x h k, x ∈ U h → x ∈ U k → h = k)
    (at_rational : ∀ r, j r ∈ U (f r)) :
    ∃ g : G →* H, IsLocallyConstant g ∧ (∀ x, x ∈ U (g x)) ∧ ∀ r, g (j r) = f r := by
  have cover (x : G) : ∃ h, x ∈ U h := by
    rw [← Set.mem_iUnion]
    exact dense.induction_on x (isClosed_iUnion_of_finite cl)
      (fun r => Set.mem_iUnion.mpr ⟨_,at_rational r⟩)
  choose g hg using cover
  have rat (r) : g (j r) = f r := disjoint _ _ _ (hg _) (at_rational r)
  have op (h) : IsOpen (U h) := by
    have eq : (U h)ᶜ = ⋃ k : {k // k ≠ h}, U k.val := by
      ext x
      rw [Set.mem_iUnion]
      exact ⟨fun n => ⟨⟨g x,fun e => n (e ▸ hg x)⟩,hg x⟩,
        fun ⟨k,hk⟩ hx => k.property (disjoint x _ _ hk hx)⟩
    rw [← isClosed_compl_iff,eq]
    exact isClosed_iUnion_of_finite fun k => cl _
  have lc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(op _).mem_nhds (hg x)] with y hy
    exact disjoint _ _ _ (hg y) hy
  let : TopologicalSpace H := ⊥
  let : DiscreteTopology H := ⟨rfl⟩
  have ct := lc.continuous
  have mul (x y) : g (x*y) = g x * g y := by
    refine dense.induction_on (p := fun a => g (a*y) = g a * g y) x
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro r
    refine dense.induction_on (p := fun a => g (j r*a) = g (j r) * g a) y
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro s
    rw [← map_mul,rat,rat,rat,map_mul]
  exact ⟨MonoidHom.mk' g mul,lc,hg,rat⟩

end
end ACSP.Arithmetic.Dihedral.Cyclic
