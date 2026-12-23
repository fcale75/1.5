import ACSP.ReplaceFactor

/-! # A compact open subgroup away from a single factor

Realize the group away from v as the kernel of projection to v.
Its product with any compact open subgroup at v cuts out exactly
the prescribed condition on elements with trivial v-component.
-/
namespace ACSP.Detection.Factor
open scoped Pointwise
noncomputable section
variable {L A : Type} [Group L] [Group A] (v : Factor L A)

theorem proj_outside (x : A) : v.proj (v.outside x) = 1 := by
  change v.proj (x * (v.incl (v.proj x))⁻¹) = 1
  rw [map_mul,map_inv,v.left,mul_inv_cancel]

def away : A →* v.proj.ker :=
  v.outside.codRestrict _ (fun x => v.proj_outside x)

theorem away_outside (x : A) : v.away (v.outside x) = v.away x :=
  Subtype.ext (v.outside_eq (v.proj_outside x))

variable [TopologicalSpace L] [TopologicalSpace A] [IsTopologicalGroup A]
    (inc : Continuous v.incl) (pr : Continuous v.proj)
    (K : OpenSubgroup L) (U : OpenSubgroup v.proj.ker)

def productLevel (inc : Continuous v.incl) (pr : Continuous v.proj) : OpenSubgroup A :=
  OpenSubgroup.comap v.proj pr K ⊓ OpenSubgroup.comap v.away
    ((continuous_id.mul (inc.comp pr).inv).subtype_mk _) U

include inc pr

theorem product_outside (x : A) :
    v.outside x ∈ v.productLevel K U inc pr ↔ v.away x ∈ U := by
  change v.proj (v.outside x) ∈ K ∧ v.away (v.outside x) ∈ U ↔ _
  rw [v.proj_outside,v.away_outside]
  exact and_iff_right K.one_mem

theorem product_compact (ck : IsCompact (K : Set L))
    (cu : IsCompact (U : Set v.proj.ker)) :
    IsCompact (v.productLevel K U inc pr : Set A) := by
  apply ((cu.image continuous_subtype_val).mul (ck.image inc)).of_isClosed_subset
    (OpenSubgroup.isClosed _)
  intro x hx
  change v.proj x ∈ K ∧ v.away x ∈ U at hx
  exact ⟨_,⟨_,hx.2,rfl⟩,_,⟨_,hx.1,rfl⟩,inv_mul_cancel_right _ _⟩

end
end ACSP.Detection.Factor
