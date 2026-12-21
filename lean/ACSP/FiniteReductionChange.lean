import ACSP.FiniteReductionLimit

/-! # Restricting an arbitrary family of reductions to an open subgroup -/
namespace ACSP.Arithmetic.Principal
open Levels CategoryTheory ProfiniteGrp.ProfiniteCompletion
noncomputable section

namespace Reductions
variable {Γ Δ : Type} [Group Γ] [Group Δ] (f : Δ →* Γ)
    (A : Reductions Γ) (B : Reductions Δ)

theorem lift_kernel {n : ℕ+} (sub : (A.level n).toSubgroup ≤ f.range)
    {x : Hat Γ} (hx : x ∈ A.projection.ker) : ∃ y, completedInclusion f y = x := by
  change x ∈ Set.range (completedInclusion f)
  apply (isCompact_range (completed_cont f)).isClosed.closure_subset
  rw [mem_closure_iff]
  intro S op mem
  obtain ⟨g,hs,hg⟩ := (inclusion_dense Γ).exists_mem_open
    (op.inter (A.clopen n).2) ⟨x,mem,(A.mem_kernel x).mp hx n⟩
  obtain ⟨y,rfl⟩ := sub ((A.integral n g).mp hg)
  exact ⟨_,hs,_,completed_apply f y⟩

theorem into_kernel
    (forward : ∀ n, ∃ m, ∀ x ∈ (B.level m).toSubgroup, f x ∈ (A.level n).toSubgroup)
    {y : Hat Δ} (hy : y ∈ B.projection.ker) : completedInclusion f y ∈ A.projection.ker := by
  apply (A.mem_kernel _).mpr
  intro n
  obtain ⟨m,hm⟩ := forward n
  refine dense_imp (inclusion_dense Δ) (B.clopen m).2
    ((A.clopen n).1.preimage (completed_cont f)) ?_ y ((B.mem_kernel _).mp hy m)
  intro x hx
  change completedInclusion f (inclusion Δ x) ∈ A.identitySet n
  rw [completed_apply,A.integral]
  exact hm x ((B.integral m x).mp hx)

theorem restrict_kernel (inj : Function.Injective f)
    (forward : ∀ n, ∃ m, ∀ x ∈ (B.level m).toSubgroup, f x ∈ (A.level n).toSubgroup)
    (back : ∀ n, ∃ m, (A.level m).toSubgroup ≤ (B.level n).toSubgroup.map f) :
    Nonempty (B.projection.ker ≃ₜ* A.projection.ker) := by
  obtain ⟨n,hn⟩ := back 1
  have sub : (A.level n).toSubgroup ≤ f.range := by
    intro x hx
    obtain ⟨y,_,e⟩ := hn hx
    exact ⟨y,e⟩
  let g := ((completedInclusion f).comp B.projection.ker.subtype).codRestrict A.projection.ker
    (fun x => into_kernel f A B forward x.property)
  have bij : Function.Bijective g := by
    constructor
    · intro x y e
      exact Subtype.ext (completed_injective f inj (Subgroup.finiteIndex_of_le sub)
        (congrArg Subtype.val e))
    intro x
    obtain ⟨y,hy⟩ := lift_kernel f A sub x.property
    refine ⟨⟨y,(B.mem_kernel y).mpr ?_⟩,Subtype.ext hy⟩
    intro j
    obtain ⟨m,hm⟩ := back j
    have k : completedInclusion f y ∈ A.projection.ker := hy.symm ▸ x.property
    refine dense_imp (inclusion_dense Δ) ((A.clopen m).2.preimage (completed_cont f))
      (B.clopen j).1 ?_ y ((A.mem_kernel _).mp k m)
    intro z hz
    change completedInclusion f (inclusion Δ z) ∈ A.identitySet m at hz
    rw [completed_apply,A.integral] at hz
    obtain ⟨w,hw,eq⟩ := hm hz
    exact (B.integral j z).mpr (inj eq ▸ hw)
  let e := MulEquiv.ofBijective g bij
  have : CompactSpace B.projection.ker := isCompact_iff_compactSpace.mp
    (isClosed_eq B.projection_continuous (continuous_const (y := 1))).isCompact
  have ct : Continuous e.toEquiv :=
    ((completed_cont f).comp continuous_subtype_val).subtype_mk _
  exact ⟨⟨e,ct,ct.homeoOfEquivCompactToT2.continuous_invFun⟩⟩

end Reductions
end
end ACSP.Arithmetic.Principal
