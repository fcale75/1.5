import ACSP.CechDirectImage
import ACSP.CechFactorClass

/-! # Naturality of the comparison with a quotient of sections -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (D : Atlas X s o) {S T : ShortComplex X.Modules} (a : S ⟶ T)

set_option maxHeartbeats 800000

def quotientMap :
    sectionQuotient p S →ₗ[k] sectionQuotient p T :=
  (onSections p S.g ⊤).range.mapQ (onSections p T.g ⊤).range
    (onSections p a.τ₃ ⊤) (by
      rintro _ ⟨z,rfl⟩
      refine ⟨onSections p a.τ₂ ⊤ z,?_⟩
      change onSections p (a.τ₂ ≫ T.g) ⊤ z = onSections p (S.g ≫ a.τ₃) ⊤ z
      rw [a.comm₂₃])

variable [CharP k 2]

theorem RelatedSection.map {x : firstCohomology p D S.X₁} {y : sectionQuotient p S}
    (h : RelatedSection p D S x y) :
    RelatedSection p D T (firstMap p D a.τ₁ x) (quotientMap p a y) := by
  obtain ⟨c,b,v,rfl,rfl,e,f⟩ := h
  refine ⟨onCycles p D a.τ₁ c,onTerms p D a.τ₂ 0 b,onSections p a.τ₃ ⊤ v,rfl,rfl,?_,?_⟩
  · rw [map_d,e]
    change onTerms p D (S.f ≫ a.τ₂) 1 c.val = onTerms p D (a.τ₁ ≫ T.f) 1 c.val
    rw [a.comm₁₂]
  trans onTerms p D a.τ₃ 0 (globalMap p D S.X₃ v)
  · exact funext fun _ => (onSections_restrict p a.τ₃ le_top v).symm
  rw [f]
  change onTerms p D (S.g ≫ a.τ₃) 0 b = onTerms p D (a.τ₂ ≫ T.g) 0 b
  rw [a.comm₂₃]

theorem sectionComparison_natural [TopCat.Presheaf.IsFlasque S.X₂.presheaf]
    [TopCat.Presheaf.IsFlasque T.X₂.presheaf] (x : firstCohomology p D S.X₁) :
    sectionComparison p D T (firstMap p D a.τ₁ x) =
      quotientMap p a (sectionComparison p D S x) :=
  (related_exists p D T _).choose_spec.unique
    (RelatedSection.map p D a (related_exists p D S x).choose_spec)

end
end ACSP.Inversion.ProjectivePair.Cech

