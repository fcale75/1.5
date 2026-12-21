import ACSP.InvertedCommutator

/-!
# From the congruence subgroup property with one place inverted to centrality

Let P be the inverse image of a perfect local factor H. Its commutator
subgroup projects onto H. Strong approximation and the congruence subgroup
property after inverting the place then put C in the closure of [P,P].
If P acts trivially on C/N, the lifts of the complementary factors fix
this closure modulo N, so the entire completion acts trivially on C/N.
-/
namespace ACSP.Arithmetic
open Topology Detection Kernel
open scoped commutatorElement
attribute [local instance] Kernel.conjugation
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    (ρ : R →* G) (U : OpenSubgroup G) (v : Factor L G)
    (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (csp : InvertedCSP ρ v.incl.range U)

include cp dense csp in
theorem central_after_inverting [Group.IsPerfect L] :
    Centrality (p ρ U).ker (p ρ U) v.incl.range := by
  let H := v.incl.range
  let P := H.comap (p ρ U)
  have : H.Normal := v.normal
  have : Group.IsPerfect H := Group.IsPerfect.ofSurjective
    (f := v.incl.rangeRestrict) v.incl.rangeRestrict_surjective
  have onto := (properties ρ U cp dense).1
  have ct : Continuous (p ρ U) := projection_continuous _ _
  have sub := inverted_closure ρ (p ρ U) (j ρ U) (fun _ => rfl) U H ct
    (rational_dense _ _) (compact ρ U cp) csp (⁅P,P⁆) (perfect_image (p ρ U) H onto)
  intro N norm cl _ fixed a x
  obtain ⟨h,e⟩ := onto (v.incl (v.proj (p ρ U a)))
  let b := h⁻¹*a
  have hb : v.proj (p ρ U b) = 1 := by
    unfold b
    rw [map_mul,map_inv,e,map_mul,map_inv,v.left,inv_mul_cancel]
  have away : ∀ g ∈ H, Commute (p ρ U b) g := by
    rintro _ ⟨y,rfl⟩
    exact (v.apart y _ hb).symm
  have l := commutator_closure (p ρ U) H N fixed ct cl sub b away x
  have r := fixed h ⟨_,e.symm⟩ (b • x)
  have u := N.mul_mem r l
  rw [mul_assoc,inv_mul_cancel_left,← mul_smul,show h*b = a from mul_inv_cancel_left _ _] at u
  exact u

end
end ACSP.Arithmetic
