import ACSP.ArithmeticClosure
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The projection from the arithmetic completion

Compactness over one open subgroup and density imply surjectivity,
openness and properness. No countability assumption is needed.
-/
namespace ACSP.Arithmetic
open Topology Set
variable {E G : Type*} [Group E] [Group G] [TopologicalSpace E] [TopologicalSpace G]
    [IsTopologicalGroup E] [IsTopologicalGroup G] [T2Space G] {p : E →* G}

omit [IsTopologicalGroup G] [T2Space G] in
theorem open_of_quotient (q : IsQuotientMap p) : IsOpenMap p := by
  intro S op
  apply q.isOpen_preimage.mp
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨y,hy,e⟩
  let a := x * y⁻¹
  have ha : p a = 1 := by unfold a; rw [map_mul,map_inv,e,mul_inv_cancel]
  refine ⟨(a * ·) '' S,?_,isOpenMap_mul_left a _ op,y,hy,inv_mul_cancel_right _ _⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,hz,by rw [map_mul,ha,one_mul]⟩

theorem projection_properties (ct : Continuous p) (dense : DenseRange p)
    (U : OpenSubgroup G) (cp : IsCompact (p ⁻¹' (U : Set G))) :
    Function.Surjective p ∧ IsOpenMap p ∧ IsProperMap p := by
  have localCompact (y : G) : ∃ V : Set G, IsOpen V ∧ y ∈ V ∧ IsCompact (p ⁻¹' V) := by
    let V := {z | y⁻¹*z ∈ U}
    have o : IsOpen V := U.isOpen.preimage (continuous_const.mul continuous_id)
    have m : y ∈ V := by change y⁻¹*y ∈ U; rw [inv_mul_cancel]; exact U.one_mem
    obtain ⟨x,hx⟩ := dense.exists_mem_open o ⟨y,m⟩
    have h : p ⁻¹' V = (x * ·) '' (p ⁻¹' (U : Set G)) := by
      ext z
      constructor
      · intro hz
        refine ⟨x⁻¹*z,?_,mul_inv_cancel_left _ _⟩
        have mem := U.mul_mem (U.inv_mem (show y⁻¹*p x ∈ U from hx))
          (show y⁻¹*p z ∈ U from hz)
        change p (x⁻¹*z) ∈ U
        rw [map_mul,map_inv]
        rwa [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at mem
      rintro ⟨z,hz,rfl⟩
      change y⁻¹ * p (x*z) ∈ U
      rw [map_mul,← mul_assoc]
      exact U.mul_mem hx hz
    exact ⟨V,o,m,h.symm ▸ cp.image (continuous_const.mul continuous_id)⟩
  have cl : IsClosedMap p := by
    intro S cs
    apply isClosed_of_closure_subset
    intro y hy
    obtain ⟨V,o,m,c⟩ := localCompact y
    have e : p '' S ⊆ Vᶜ ∪ p '' ((p ⁻¹' V) ∩ S) := by
      rintro _ ⟨z,hz,rfl⟩
      by_cases h : p z ∈ V
      · exact Or.inr ⟨z,⟨h,hz⟩,rfl⟩
      exact Or.inl h
    have k := (closure_minimal e (o.isClosed_compl.union
      ((c.inter_right cs).image ct).isClosed) hy).resolve_left (not_not.mpr m)
    exact Set.image_mono Set.inter_subset_right k
  have onto : Function.Surjective p := fun y => cl.isClosed_range.closure_subset (dense y)
  refine ⟨onto,open_of_quotient (cl.isQuotientMap ct onto),
    isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨ct,cl,fun y => ?_⟩⟩
  obtain ⟨V,_,m,c⟩ := localCompact y
  exact c.of_isClosed_subset (isClosed_singleton.preimage ct)
    (Set.preimage_mono (Set.singleton_subset_iff.mpr m))

end ACSP.Arithmetic
