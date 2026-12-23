import ACSP.HurwitzCharacterField
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The two nontrivial cubic summands

In characteristic two the sum of the three translates projects
onto the fixed part. When this vanishes, the identity is the sum
of the two remaining projections.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent groupCohomology
noncomputable section
variable {k V : Type} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
    (T : Module.End k V) (cube : ∀ v, T (T (T v)) = v)
    (z : k) (root : z^2 + z + 1 = 0)

include root in
theorem root_sum : z^2 + z = 1 :=
  (eq_neg_of_add_eq_zero_left root).trans (CharTwo.neg_eq _)

include root in
omit [CharP k 2] in
theorem other_root : (z^2)^2 + z^2 + 1 = 0 := by
  rw [show (z^2)^2 = z^3*z by ring,cube_scalar z root,one_mul,add_comm z]
  exact root

def weighted (x : V) : V := x + z^2 • T x + z • T (T x)

include cube root in
omit [CharP k 2] in
theorem weighted_mem (x : V) : weighted T z x ∈ eigenspace T z := by
  rw [mem_eigenspace_iff,weighted,map_add,map_add,map_smul,map_smul,cube,
    smul_add,smul_add,← mul_smul,← mul_smul,← pow_succ',cube_scalar z root,
    one_smul,← sq]
  abel

include cube in
omit [CharP k 2] in
theorem trace_zero (no : Subsingleton (eigenspace T 1)) (x : V) :
    x + T x + T (T x) = 0 := by
  have m : x + T x + T (T x) ∈ eigenspace T 1 := by
    rw [mem_eigenspace_iff,map_add,map_add,cube,one_smul]
    abel
  exact congrArg Subtype.val (no.elim ⟨_,m⟩ 0)

include cube root in
theorem split_sum (no : Subsingleton (eigenspace T 1)) (x : V) :
    weighted T z x + weighted T (z^2) x = x := by
  have twice : x + x = 0 := by
    simpa only [add_smul,one_smul,zero_smul] using
      congrArg (fun a : k => a • x) (CharTwo.add_self_eq_zero (1 : k))
  have h := trace_zero T cube no x
  rw [add_assoc] at h
  rw [weighted,weighted,show (z^2)^2 = z^3*z by ring,cube_scalar z root,one_mul,
    add_add_add_comm,add_add_add_comm x,twice,zero_add,← add_smul,← add_smul,
    add_comm z (z^2),root_sum z root,one_smul,one_smul]
  exact add_left_cancel (h.trans twice.symm)

def sumMap : (eigenspace T z × eigenspace T (z^2)) →ₗ[k] V :=
  (eigenspace T z).subtype.coprod (eigenspace T (z^2)).subtype

include cube root in
theorem split_bijective (no : Subsingleton (eigenspace T 1)) :
    Function.Bijective (sumMap T z) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ h
    change u.val + v.val = 0 at h
    have e := congrArg T h
    rw [map_add,map_zero,mem_eigenspace_iff.mp u.property,mem_eigenspace_iff.mp v.property,
      eq_neg_of_add_eq_zero_right h,smul_neg,← sub_eq_add_neg,← sub_smul,
      sub_eq_add_neg,CharTwo.neg_eq,add_comm z,root_sum z root,one_smul] at e
    exact Prod.ext (Subtype.ext e) (Subtype.ext (by rw [e,zero_add] at h; exact h))
  intro x
  exact ⟨(⟨_,weighted_mem T cube z root x⟩,⟨_,weighted_mem T cube _ (other_root z root) x⟩),
    split_sum T cube z root no x⟩

end
end ACSP.Hurwitz.LevelSpace
