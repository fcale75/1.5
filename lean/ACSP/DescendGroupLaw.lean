import ACSP.ProductFlatEpi

/-! # Descending a homomorphism through a flat surjective group morphism -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory MonObj
noncomputable section
variable {S : Scheme.{0}} {Y X : Over S} (f : Y ⟶ X)
set_option maxHeartbeats 1000000

variable {Z : Over S} [GrpObj X] [GrpObj Y] [GrpObj Z] [IsMonHom f]

theorem descend_group_law [Flat f.left] [Surjective f.left] (g : X ⟶ Z)
    (h : IsMonHom (f ≫ g)) : IsMonHom g := by
  constructor
  · rw [← IsMonHom.one_hom f,Category.assoc,IsMonHom.one_hom]
  · have := flat_epi_square f
    apply (cancel_epi (f ⊗ₘ f)).mp
    rw [← Category.assoc,← IsMonHom.mul_hom f,Category.assoc,IsMonHom.mul_hom (f ≫ g),
      ← Category.assoc,tensorHom_comp_tensorHom]

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
