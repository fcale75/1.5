import ACSP.CompletionFiniteIndex

/-! # Principal levels inside an open neighborhood of the congruence kernel -/
namespace ACSP.Arithmetic.Principal
open Levels
noncomputable section
variable {Γ T : Type} [Group Γ] [Fintype T] [DecidableEq T]
    (A : Γ →* Module.End ℤ (T → ℤ))

theorem inside_open {O : Set (Hat Γ)} (op : IsOpen O) (sub : (kernel A : Set (Hat Γ)) ⊆ O) :
    ∃ n : ℕ+, ∀ g ∈ (subgroup A n).toSubgroup, inclusion Γ g ∈ O := by
  by_contra! bad
  have fin (s : Finset ℕ+) : (Oᶜ ∩ ⋂ j ∈ s, atIdentity A j).Nonempty := by
    let r := ∏ j ∈ s, j
    obtain ⟨g,hg,no⟩ := bad r
    refine ⟨inclusion Γ g,no,Set.mem_iInter₂.mpr ?_⟩
    intro j hj
    have d : j ∣ r := Finset.dvd_prod_of_mem id hj
    exact (inclusion_mem A j g).mpr (refine_level A d hg)
  obtain ⟨x,no,hx⟩ := op.isClosed_compl.isCompact.inter_iInter_nonempty
    (atIdentity A) (fun n => (coordinate_clopen A n).1) fin
  exact no (sub (show x ∈ kernel A from fun n => Set.mem_iInter.mp hx n))

end
end ACSP.Arithmetic.Principal
