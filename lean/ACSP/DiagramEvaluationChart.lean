import ACSP.DiagramEvaluation

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable [Fintype ι] {G : Type} {r : ℕ}

namespace Twist

variable {M : Finset ι → Submodule k V} (t : Action ι k V) (i : G → ι) (v : G → V)

theorem value_mem (h : t.Stable M) (j : ι) (l : G × Weight ι r)
    (ext : ∀ g, t.move (r • step j (i g)) (v g) ∈ M {j})
    (legal : negative l ⊆ ({j} : Finset ι)) :
    value t i v l ∈ M {j} := by
  have a := h.weights (Finset.mem_singleton_self j) (ext l.1) l.2.val (nonnegative j l legal)
  rw [← Action.apply_add] at a
  have eq : (l.2.val - (∑ z, l.2.val z) • basis j) + r • step j (i l.1) =
      l.2.val + r • basis (i l.1) := by
    have e : (∑ z, l.2.val z) • basis j = -(r • basis j) := by
      rw [l.2.property,neg_smul,natCast_zsmul]
    rw [e,step,smul_sub]
    abel
  rw [eq] at a
  exact a

theorem evaluation_le (h : t.Stable M) (j : ι)
    (ext : ∀ g, t.move (r • step j (i g)) (v g) ∈ M {j}) :
    (monomials negative k {j}).map (evaluate t i v r) ≤ M {j} := by
  rintro _ ⟨x,hx,rfl⟩
  apply test hx
  intro l _ hl
  rw [evaluate_single]
  exact Submodule.smul_mem _ _ (value_mem t i v h j l ext hl)

theorem evaluation_onto (h : t.Coherent M)
    (ext : ∀ j g, t.move (r • step j (i g)) (v g) ∈ M {j})
    (gen : ∀ j, ∀ N : Submodule k V, Operators.invariantSpace (t.chart j) N →
      (∀ g, i g = j → v g ∈ N) → M {j} ≤ N) (j : ι) :
    (monomials negative k {j}).map (evaluate t i v r) = M {j} := by
  refine le_antisymm (evaluation_le t i v h.stable j (ext j)) (gen j _ ?_ ?_)
  · exact ((stable j).image (equivariant t i v j)) {j} j (Finset.mem_singleton_self j)
  · rintro g rfl
    exact ⟨_,single_mem _ _ _ _ (corner_subset _ _ _),at_own_chart t i v g r⟩

end Twist
end Diagram
end
end ACSP.Polarization.Finiteness
