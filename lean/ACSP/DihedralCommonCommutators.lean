import ACSP.DihedralCommonCompletion
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Lifting two commutators independently

If x and its conjugate are both in the derived subgroup of the
congruence quotient, x has a lift in the completed common level
whose first image is in the derived subgroup. The second image
differs from a commutator by an element of the congruence kernel.
-/
namespace ACSP.Arithmetic.Dihedral
open Levels Principal
noncomputable section
variable {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {q : Hat Γ →* G} {J : Subgroup Γ} {b : J →* Γ}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem lift_derived (onto : Function.Surjective q) {x : G} (d : x ∈ commutator G) :
    ∃ z ∈ commutator (Hat Γ), q z = x := by
  change x ∈ (commutator (Hat Γ)).map q
  rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top,
    MonoidHom.range_eq_top.mpr onto]
  exact d

namespace IsogenyLevel
variable (B : IsogenyLevel q J b)
variable [T2Space G]

theorem lift_pair (onto : Function.Surjective q) (x : B.U.toSubgroup)
    (first : x.val ∈ commutator G) (second : B.conjugate x ∈ commutator G) :
    ∃ z : Hat J, completedInclusion J.subtype z ∈ commutator (Hat Γ) ∧
      q (completedInclusion J.subtype z) = x.val ∧
      ∃ t ∈ commutator (Hat Γ), completedInclusion b z * t⁻¹ ∈ q.ker := by
  obtain ⟨a,ha,hq⟩ := lift_derived onto first
  obtain ⟨t,ht,htq⟩ := lift_derived onto second
  obtain ⟨z,rfl⟩ := B.lift (x := a) (by rw [hq]; exact x.property)
  refine ⟨z,ha,hq,t,ht,?_⟩
  rw [MonoidHom.mem_ker,map_mul,map_inv,B.conjugated,htq,mul_inv_eq_one]
  exact congrArg B.conjugate (Subtype.ext hq)

end IsogenyLevel
end
end ACSP.Arithmetic.Dihedral
