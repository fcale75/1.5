import ACSP.CoverComplexConnecting

namespace ACSP.Polarization.Finiteness.CoverComplex
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Inversion.ProjectivePair.Cech FirstPull
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] hasExtForEuler
variable {k : Type} [Field k] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) {M N : X.Modules}
    {S : ShortComplex X.Modules} (e : S.ShortExact)

variable [TopCat.Presheaf.IsFlasque S.X₂.presheaf]

include e in
theorem finite_one (h : FiniteModulo ⊤ (LinearMap.range (onSections p S.g ⊤))) :
    Module.Finite k (sheafGroup p S.X₁ 1) := by
  obtain ⟨A,hA,le⟩ := h
  have := Module.Finite.of_fg hA
  let f := (Snapper.connecting p e 0).comp (sectionsEquiv p S.X₃).toLinearMap
  have van (x : Sections p S.X₂ ⊤) : f (onSections p S.g ⊤ x) = 0 := by
    change Snapper.connecting p e 0 (sectionsEquiv p S.X₃ (onSections p S.g ⊤ x)) = 0
    rw [← natural]
    exact (Snapper.exact_right p e 0 _).mpr ⟨_,rfl⟩
  have sur : Function.Surjective f :=
    (onto p e 0).comp (sectionsEquiv p S.X₃).surjective
  refine Module.Finite.of_surjective (f.domRestrict A) ?_
  intro x
  obtain ⟨y,rfl⟩ := sur x
  obtain ⟨a,ha,_,⟨z,rfl⟩,eq⟩ := Submodule.mem_sup.mp (le (show y ∈ (⊤ : Submodule k _) from trivial))
  exact ⟨⟨a,ha⟩,show f a = f y by rw [← eq,map_add,van,add_zero]⟩

end
end ACSP.Polarization.Finiteness.CoverComplex
