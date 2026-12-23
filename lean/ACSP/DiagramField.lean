import ACSP.DiagramRatioGenerators

namespace ACSP.Polarization.Finiteness.Diagram
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {k K ι : Type} [Field k] [Field K] [Algebra k K] [DecidableEq ι] [Fintype ι]
    (u : ι → K) (ne : ∀ i, u i ≠ 0)

/-- Čech finiteness for rational sections in characteristic two.
The subspace on each chart is finite over the affine coordinate
algebra, and each further intersection localizes the sections. -/
structure FieldCharts (k : Type) [Field k] [Algebra k K]
    (M : Finset ι → Submodule k K) : Prop where
  regular : ∀ i, u i ≠ 0
  mono : Monotone M
  mul : ∀ J, ∀ i ∈ J, ∀ j, ∀ x ∈ M J, (u j / u i) * x ∈ M J
  clear : ∀ J, ∀ i ∈ J, ∀ j, ∀ x ∈ M (insert j J), ∃ n : ℕ, (u j / u i)^n * x ∈ M J
  finite : ∀ i, ∃ (s : Finset K) (z : K),
    ∀ x, x ∈ M {i} ↔ ∃ y ∈ Submodule.span
      (Algebra.adjoin k (Set.range (fun j => u j / u i))) (s : Set K), y * z = x

variable {u} {M : Finset ι → Submodule k K}

theorem FieldCharts.coherent (h : FieldCharts u k M) : (ratios u k h.regular).Coherent M where
  mono := h.mono
  stable := by
    intro J i hi j x hx
    rw [ratios_apply]
    exact h.mul J i hi j _ hx
  localizes := by
    intro J i hi j x hx
    obtain ⟨n,hn⟩ := h.clear J i hi j x hx
    exact ⟨n,by rw [ratios_power]; exact hn⟩
  finite := by
    intro i
    obtain ⟨s,z,span⟩ := h.finite i
    exact ratio_generators u h.regular i (M {i}) s z span

theorem FieldCharts.finite_cech [CharP k 2] [Nonempty ι] (h : FieldCharts u k M) (n : ℕ) :
    small M n := h.coherent.finite_cech n

end
end ACSP.Polarization.Finiteness.Diagram
