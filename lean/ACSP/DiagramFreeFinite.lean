import ACSP.DiagramMonomials
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Data.Fintype.Powerset

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable {L : Type} (D : L → Set ι)

variable [Fintype ι]

omit [DecidableEq ι] in
theorem decompose (x : Finset ι → L →₀ k) :
    ∃ s : Finset L, ∑ l ∈ s, act (component l) x = x := by
  let s := Finset.univ.biUnion fun J => (x J).support
  refine ⟨s,?_⟩
  funext J
  rw [Finset.sum_apply]
  change ∑ l ∈ s, Finsupp.single l (x J l) = x J
  have h : (x J).support ⊆ s := fun l h => Finset.mem_biUnion.mpr ⟨J,Finset.mem_univ _,h⟩
  rw [← Finset.sum_subset h]
  · exact Finsupp.sum_single (x J)
  · intro l _ h
    simp [Finsupp.notMem_support_iff.mp h]

theorem free_finite [CharP k 2] (s : Finset L)
    (h : ∀ l ∉ s, (D l).Nonempty ∧ ∃ i, i ∉ D l) (n : ℕ) :
    small (monomials D k) n := by
  let R (l : L) : Submodule k (Finset ι → L →₀ k) :=
    LinearMap.range (act (Finsupp.lsingle l : k →ₗ[k] L →₀ k))
  have fg (l : L) : (R l).FG := Submodule.fg_range _
  refine ⟨_,Submodule.fg_biSup s R (fun l _ => fg l),fun x hx => ?_⟩
  obtain ⟨t,eq⟩ := decompose x
  rw [← eq]
  apply Submodule.sum_mem
  intro l _
  by_cases e : l ∈ s
  · apply Submodule.mem_sup_left
    apply (le_iSup₂ (f := fun l (_ : l ∈ s) => R l) l e : R l ≤ _)
    exact ⟨fun J => x J l,rfl⟩
  · obtain ⟨a,i,hi⟩ := h l e
    exact Submodule.mem_sup_right (mixed D n x hx l a i hi)

end Diagram
end
end ACSP.Polarization.Finiteness
