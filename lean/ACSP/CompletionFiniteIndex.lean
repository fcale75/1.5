import ACSP.CompletionCriterion
import ACSP.IntegerLimit

/-! # The completed inclusion of a finite index subgroup

Every finite quotient of the smaller group is detected by a finite
quotient of the larger group. If the subgroup contains a principal
congruence subgroup, its completed image contains the whole
congruence kernel. -/
namespace ACSP.Arithmetic.Principal
open Levels
noncomputable section
variable {Γ Δ T : Type} [Group Γ] [Group Δ] (f : Δ →* Γ)

def completedInclusion : Hat Δ →* Hat Γ := hatMap ((inclusion Γ).comp f)

theorem completed_cont : Continuous (completedInclusion f) :=
  hatMap_continuous _

theorem completed_apply (x : Δ) :
    completedInclusion f (inclusion Δ x) = inclusion Γ (f x) := hatMap_apply _ _

theorem completed_injective (inj : Function.Injective f) (fin : f.range.FiniteIndex) :
    Function.Injective (completedInclusion f) := by
  apply hatMap_injective
  intro N
  have index : (N.toSubgroup.map f).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,Subgroup.index_map_of_injective _ inj]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero fin.index_ne_zero
  obtain ⟨V,hV⟩ := inclusion_cofinal Γ _ index
  refine ⟨V,V.toOpenSubgroup.isOpen,V.one_mem,?_⟩
  intro x hx
  obtain ⟨y,hy,e⟩ := hV (show f x ∈ V.toOpenSubgroup.toSubgroup.comap (inclusion Γ) from hx)
  exact inj e ▸ hy

variable [Fintype T] [DecidableEq T] (A : Γ →* Module.End ℤ (T → ℤ))

def atIdentity (n : ℕ+) : Set (Hat Γ) := {x | x.val (subgroup A n) = 1}

theorem inclusion_mem (n : ℕ+) (x : Γ) :
    inclusion Γ x ∈ atIdentity A n ↔ x ∈ (subgroup A n).toSubgroup :=
  QuotientGroup.eq_one_iff x

theorem kernel_closed : IsClosed (kernel A : Set (Hat Γ)) := by
  have eq : (kernel A : Set (Hat Γ)) = ⋂ n, atIdentity A n :=
    Set.ext fun x => by rw [Set.mem_iInter]; rfl
  rw [eq]
  exact isClosed_iInter fun n => (coordinate_clopen A n).1

theorem kernel_lift {n : ℕ+} (sub : (subgroup A n).toSubgroup ≤ f.range)
    {x : Hat Γ} (hx : x ∈ kernel A) : ∃ y, completedInclusion f y = x := by
  change x ∈ Set.range (completedInclusion f)
  apply (isCompact_range (completed_cont f)).isClosed.closure_subset
  rw [mem_closure_iff]
  intro S op mem
  obtain ⟨g,hs,hg⟩ := (inclusion_dense Γ).exists_mem_open
    (op.inter (coordinate_clopen A n).2) ⟨x,mem,hx n⟩
  obtain ⟨y,rfl⟩ := sub ((inclusion_mem A n g).mp hg)
  exact ⟨_,hs,_,completed_apply f y⟩

end
end ACSP.Arithmetic.Principal
