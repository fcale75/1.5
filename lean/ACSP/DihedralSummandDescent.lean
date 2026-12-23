import ACSP.DihedralPlaneClass
import ACSP.ReflectionRestriction

/-! # Descent of a splitting on the closure of a rational subgroup

If the character vanishes on the part of the kernel in this closure,
the splitting cochain is constant on each fibre there. The projection
is proper, so the descended cochain is continuous on every local plane.
-/
namespace ACSP.Kernel
open Topology
noncomputable section
variable {E G P : Type} [Group E] [Group G] [Group P]
    [TopologicalSpace E] [TopologicalSpace G] [TopologicalSpace P]

theorem descend_on_subgroup {p : E →* G} (closed : IsClosedMap p)
    (S : Subgroup E) (cs : IsClosed (S : Set E))
    (t : E → Circle) (ct : Continuous t) (b : G × G → Circle)
    (norm : ∀ x, b (x,1) = 0) (ht : ∀ x y, t x + t y - t (x*y) = b (p x,p y))
    (kill : ∀ z : p.ker, z.val ∈ S → t z.val = 0)
    (a : P →* G) (ca : Continuous a) (sub : ∀ x, a x ∈ S.map p) :
    ∃ u : P → Circle, Continuous u ∧ ∀ x y, b (a x,a y) = u x + u y - u (x*y) := by
  have fixed (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) (e : p x = p y) : t x = t y := by
    obtain ⟨z,rfl⟩ := same_image e
    have hz : z.val ∈ S := (S.mul_mem_cancel_left hx).mp hy
    have h := ht x z.val
    rw [MonoidHom.mem_ker.mp z.property,norm,kill z hz,add_zero,sub_eq_zero] at h
    exact h
  choose s hs he using (show ∀ x, ∃ y ∈ S, p y = a x from sub)
  refine ⟨t ∘ s,continuous_iff_isClosed.mpr ?_,fun x y => ?_⟩
  · intro K hK
    have eq : (t ∘ s) ⁻¹' K = a ⁻¹' (p '' ((S : Set E) ∩ t ⁻¹' K)) := by
      ext x
      constructor
      · exact fun hx => ⟨s x,⟨hs x,hx⟩,he x⟩
      rintro ⟨y,⟨hy,h⟩,e⟩
      change t (s x) ∈ K
      rw [fixed _ (hs x) _ hy ((he x).trans e.symm)]
      exact h
    rw [eq]
    exact (closed _ (cs.inter (hK.preimage ct))).preimage ca
  have same := fixed _ (S.mul_mem (hs x) (hs y)) _ (hs (x*y))
    (by rw [map_mul,he,he,he,map_mul])
  simpa only [he,same,Function.comp_apply] using (ht (s x) (s y)).symm

end
end ACSP.Kernel

namespace ACSP.Arithmetic.Dihedral
open Kernel Topology
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {ρ : R →* G} {U : OpenSubgroup G}

theorem lift_from_closure (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (S : Subgroup R) :
    (S.map ρ).topologicalClosure ≤ (S.map (j ρ U)).topologicalClosure.map (p ρ U) := by
  apply Subgroup.topologicalClosure_minimal
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨j ρ U x,Subgroup.le_topologicalClosure _ ⟨x,hx,rfl⟩,rfl⟩
  exact (properties ρ U cp dense).2.2.isClosedMap _ (Subgroup.isClosed_topologicalClosure _)

end
end ACSP.Arithmetic.Dihedral
