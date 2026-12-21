import ACSP.AdelicClosure

/-!
# A direct factor in the closure of a rational subgroup

The projection is determined by continuity and the rational
points. The other inclusion, of the whole local group in the
adelic closure, is the one requiring strong approximation.
-/
namespace ACSP.Detection.Factor
open Topology Arithmetic
noncomputable section

variable {R G L M : Type} [Group R] [Group G] [Group L] [Group M]
    (D : Factor L G) {C : Subgroup G} {H : Subgroup L}
    (e : M ≃* H) (inside : H.map D.incl ≤ C)
    (project : ∀ y : C, D.proj y.val ∈ H)

def restrict (inside : H.map D.incl ≤ C) (project : ∀ y : C, D.proj y.val ∈ H) :
    Factor M C where
  incl := ((D.incl.comp H.subtype).comp e.toMonoidHom).codRestrict C
    (fun x => inside ⟨_,(e x).property,rfl⟩)
  proj := e.symm.toMonoidHom.comp ((D.proj.comp C.subtype).codRestrict H project)
  left x := by
    apply e.injective
    rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]
    exact Subtype.ext (D.left (e x).val)
  apart x y hy := by
    have eq := congrArg e hy
    rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply,map_one] at eq
    exact Subtype.ext (D.apart _ _ (congrArg Subtype.val eq)).eq

theorem restrict_part (y : C) :
    ((D.restrict e inside project).incl ((D.restrict e inside project).proj y)).val =
      D.part y.val := by
  let z : H := ⟨D.proj y.val,project y⟩
  change D.incl (e (e.symm z)).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem restrict_image :
    (C.subtype.comp (D.restrict e inside project).incl).range = H.map D.incl := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(e y).property,rfl⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨z,hz⟩ := e.surjective ⟨y,hy⟩
  exact ⟨z,congrArg D.incl (congrArg Subtype.val hz)⟩

variable [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace M]
theorem restrict_embedding (emb : IsEmbedding D.incl) (ce : IsEmbedding (fun x => (e x).val)) :
    IsEmbedding (C.subtype.comp (D.restrict e inside project).incl) :=
  emb.comp ce

omit [TopologicalSpace M] in
theorem project_closure [IsTopologicalGroup G] (ρ : R →* G) (S : Subgroup R)
    (emb : IsEmbedding D.incl) (ct : Continuous D.part) (cl : IsClosed (H : Set L))
    (rational : ∀ x ∈ S, D.proj (ρ x) ∈ H) :
    ∀ y : adelic ρ S, D.proj y.val ∈ H := by
  have c : Continuous D.proj := emb.isInducing.continuous_iff.mpr ct
  intro y
  apply closure_minimal (s := (S.map ρ : Set G)) _ (cl.preimage c) y.property
  rintro _ ⟨x,hx,rfl⟩
  exact rational x hx

end
end ACSP.Detection.Factor
