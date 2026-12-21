import ACSP.CompletionFiniteIndex

/-! # Congruence kernels for a change of integral representation

The inclusion of the smaller group must be open for the two
congruence topologies. Finite index alone would not suffice. -/
namespace ACSP.Arithmetic.Principal
open Levels
noncomputable section
variable {Γ Δ T S : Type} [Group Γ] [Group Δ] [Fintype T] [DecidableEq T]
    [Fintype S] [DecidableEq S] (f : Δ →* Γ)
    (A : Γ →* Module.End ℤ (T → ℤ)) (B : Δ →* Module.End ℤ (S → ℤ))

theorem dense_imp {X Y : Type} [TopologicalSpace Y] {j : X → Y} (d : DenseRange j)
    {P Q : Set Y} (p : IsOpen P) (q : IsClosed Q)
    (h : ∀ x, j x ∈ P → j x ∈ Q) (y : Y) (hy : y ∈ P) : y ∈ Q := by
  by_contra no
  obtain ⟨x,hp,hq⟩ := d.exists_mem_open (p.inter q.isOpen_compl) ⟨y,hy,no⟩
  exact hq (h x hp)

theorem completed_kernel_iff
    (forward : ∀ n, ∃ m, ∀ x ∈ (subgroup B m).toSubgroup, f x ∈ (subgroup A n).toSubgroup)
    (back : ∀ n, ∃ m, ∀ x, f x ∈ (subgroup A m).toSubgroup → x ∈ (subgroup B n).toSubgroup)
    (y : Hat Δ) : completedInclusion f y ∈ kernel A ↔ y ∈ kernel B := by
  constructor
  · intro hy n
    obtain ⟨m,hm⟩ := back n
    refine dense_imp (inclusion_dense Δ) ((coordinate_clopen A m).2.preimage (completed_cont f))
      (coordinate_clopen B n).1 ?_ y (hy m)
    intro x hx
    change completedInclusion f (inclusion Δ x) ∈ atIdentity A m at hx
    rw [completed_apply,inclusion_mem] at hx
    exact (inclusion_mem B n x).mpr (hm x hx)
  intro hy n
  obtain ⟨m,hm⟩ := forward n
  refine dense_imp (inclusion_dense Δ) (coordinate_clopen B m).2
    ((coordinate_clopen A n).1.preimage (completed_cont f)) ?_ y (hy m)
  intro x hx
  change completedInclusion f (inclusion Δ x) ∈ atIdentity A n
  rw [completed_apply,inclusion_mem]
  exact hm x ((inclusion_mem B m x).mp hx)

theorem change_kernel (inj : Function.Injective f)
    (forward : ∀ n, ∃ m, ∀ x ∈ (subgroup B m).toSubgroup, f x ∈ (subgroup A n).toSubgroup)
    (back : ∀ n, ∃ m, (subgroup A m).toSubgroup ≤ (subgroup B n).toSubgroup.map f) :
    Nonempty ((projection B).ker ≃ₜ* (projection A).ker) := by
  rw [projection_kernel,projection_kernel]
  obtain ⟨n,hn⟩ := back 1
  have sub : (subgroup A n).toSubgroup ≤ f.range := by
    intro x hx
    obtain ⟨y,_,e⟩ := hn hx
    exact ⟨y,e⟩
  have h := completed_kernel_iff f A B forward (by
    intro i
    obtain ⟨j,hj⟩ := back i
    refine ⟨j,?_⟩
    intro x hx
    obtain ⟨y,hy,e⟩ := hj hx
    exact inj e ▸ hy)
  let g := ((completedInclusion f).comp (kernel B).subtype).codRestrict (kernel A)
    (fun x => (h x.val).mpr x.property)
  have bij : Function.Bijective g := by
    constructor
    · intro x y e
      exact Subtype.ext (completed_injective f inj (Subgroup.finiteIndex_of_le sub)
        (congrArg Subtype.val e))
    intro x
    obtain ⟨y,hy⟩ := kernel_lift f A sub x.property
    exact ⟨⟨y,(h y).mp (hy.symm ▸ x.property)⟩,Subtype.ext hy⟩
  let e := MulEquiv.ofBijective g bij
  have : CompactSpace (kernel B) := isCompact_iff_compactSpace.mp (kernel_closed B).isCompact
  have ct : Continuous e.toEquiv :=
    ((completed_cont f).comp continuous_subtype_val).subtype_mk _
  exact ⟨⟨e,ct,ct.homeoOfEquivCompactToT2.continuous_invFun⟩⟩

end
end ACSP.Arithmetic.Principal
