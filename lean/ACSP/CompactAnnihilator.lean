import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.End

/-! # A common denominator on a compact additive group

Only the kernels are assumed closed. Countability concerns the distinct
operators on this level, not the ring of all spectral operators.
-/
namespace ACSP.Picard
noncomputable section
variable {X k Z V : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [T2Space X] [CompactSpace X] [Field k] [CommRing Z] [AddCommGroup V] [Module k V]

theorem common_denominator (θ : Z →+* k) (A : Z →+* Module.End k V) (f : X →+ V)
    (count : (Set.range A).Countable)
    (cl : ∀ z, IsClosed {x | A z (f x) = 0})
    (kill : ∀ x, ∃ z, θ z ≠ 0 ∧ A z (f x) = 0) :
    ∃ z, θ z ≠ 0 ∧ ∀ x, A z (f x) = 0 := by
  classical
  let S := Set.range (fun z : {z // θ z ≠ 0} => A z.val)
  have : Countable S := (count.mono (show S ⊆ Set.range A by
    rintro _ ⟨z,rfl⟩
    exact ⟨z.val,rfl⟩)).to_subtype
  let K : S → Set X := fun u => {x | u.val (f x) = 0}
  have closed (u : S) : IsClosed (K u) := by
    obtain ⟨_,⟨z,rfl⟩⟩ := u
    exact cl z.val
  have cover : ⋃ u, K u = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨z,nz,h⟩ := kill x
    exact Set.mem_iUnion.mpr ⟨⟨A z,⟨⟨z,nz⟩,rfl⟩⟩,h⟩
  obtain ⟨⟨_,⟨⟨z,nz⟩,rfl⟩⟩,y,hy⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  let U := interior {x | A z (f x) = 0}
  let W (t : X) := (fun x => x - t) ⁻¹' U
  have op (t : X) : IsOpen (W t) := isOpen_interior.preimage (continuous_id.sub continuous_const)
  obtain ⟨T,ht⟩ := isCompact_univ.elim_finite_subcover W op (by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x-y,?_⟩
    change x - (x-y) ∈ U
    rw [sub_sub_cancel]
    exact hy)
  choose b hb eb using kill
  have combine (s : Finset X) :
      ∃ r, θ r ≠ 0 ∧ ∀ t ∈ s, A r (f t) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨r,nr,h⟩ := ih
      refine ⟨r * b a,by rw [map_mul]; exact mul_ne_zero nr (hb a),?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|mem
      · rw [map_mul,Module.End.mul_apply,eb,map_zero]
      rw [mul_comm,map_mul,Module.End.mul_apply,h t mem,map_zero]
  obtain ⟨r,nr,hr⟩ := combine T
  refine ⟨r*z,by rw [map_mul]; exact mul_ne_zero nr nz,fun x => ?_⟩
  obtain ⟨t,mem⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  obtain ⟨ht',hx⟩ := Set.mem_iUnion.mp mem
  have e : A z (f (x-t)) = 0 := @interior_subset X _ {u | A z (f u) = 0} (x-t) hx
  have eq : A z (f x) = A z (f t) := by rwa [map_sub,map_sub,sub_eq_zero] at e
  rw [map_mul,Module.End.mul_apply,eq,← Module.End.mul_apply,← map_mul,mul_comm,
    map_mul,Module.End.mul_apply,hr t ht',map_zero]

end
end ACSP.Picard
