import ACSP.CompletionFiniteIndex

/-! # The two maps from the completed common level

It suffices to work on the intersection of the two compact open
subgroups. No automorphism of the ambient completion is needed.
-/
namespace ACSP.Arithmetic.Dihedral
open Levels Principal
noncomputable section
variable {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {q : Hat Γ →* G} {J : Subgroup Γ} {b : J →* Γ}

structure IsogenyLevel (q : Hat Γ →* G) (J : Subgroup Γ) (b : J →* Γ) where
  continuous : Continuous q
  U : OpenSubgroup G
  conjugate : U.toSubgroup →* G
  cont : Continuous conjugate
  common : ∀ x, x ∈ J ↔ q (inclusion Γ x) ∈ U
  equiv : ∀ x : J, q (inclusion Γ (b x)) =
    conjugate ⟨q (inclusion Γ x.val),(common x.val).mp x.property⟩

namespace IsogenyLevel
variable (B : IsogenyLevel q J b)

omit [IsTopologicalGroup G] in
theorem lift {x : Hat Γ} (h : q x ∈ B.U) :
    ∃ z : Hat J, completedInclusion J.subtype z = x := by
  change x ∈ Set.range (completedInclusion J.subtype)
  apply (isCompact_range (completed_cont J.subtype)).isClosed.closure_subset
  rw [mem_closure_iff]
  intro O op mem
  obtain ⟨g,hg,hq⟩ := (inclusion_dense Γ).exists_mem_open
    (op.inter (B.U.isOpen.preimage B.continuous)) ⟨x,mem,h⟩
  let z : J := ⟨g,(B.common g).mpr hq⟩
  exact ⟨_,hg,_,completed_apply J.subtype z⟩

theorem member (z : Hat J) : q (completedInclusion J.subtype z) ∈ B.U := by
  apply (inclusion_dense J).induction_on (p := fun w => q (completedInclusion J.subtype w) ∈ B.U) z
    (B.U.isClosed.preimage (B.continuous.comp (completed_cont _)))
  intro g
  rw [completed_apply]
  exact (B.common g.val).mp g.property

variable [T2Space G]

theorem conjugated (z : Hat J) : q (completedInclusion b z) =
    B.conjugate ⟨q (completedInclusion J.subtype z),B.member z⟩ := by
  have h : Continuous (fun w : Hat J =>
      (⟨q (completedInclusion J.subtype w),B.member w⟩ : B.U.toSubgroup)) :=
    (B.continuous.comp (completed_cont _)).subtype_mk _
  refine congrFun ((inclusion_dense J).equalizer (B.continuous.comp (completed_cont b))
    (B.cont.comp h) ?_) z
  funext g
  simp only [Function.comp_apply,completed_apply]
  exact B.equiv g

include B in
theorem kernel (z : Hat J) (h : completedInclusion J.subtype z ∈ q.ker) :
    completedInclusion b z ∈ q.ker := by
  have one : (⟨q (completedInclusion J.subtype z),B.member z⟩ : B.U.toSubgroup) = 1 :=
    Subtype.ext (MonoidHom.mem_ker.mp h)
  rw [MonoidHom.mem_ker,B.conjugated,one,map_one]

end IsogenyLevel
end
end ACSP.Arithmetic.Dihedral
