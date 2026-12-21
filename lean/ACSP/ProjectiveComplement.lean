import ACSP.SchemeComplement
import ACSP.GroupSchemeOrigin

/-! # A projective embedding of the complementary factor and an affine cover of the quotient -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {k : Type} [Field k] {X Z : Over (Spec (CommRingCat.of k))}
    [IsProper Z.hom] {Λ A : Type} [CommRing A] [SetLike Λ A] [AddSubgroupClass Λ A]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜] (e : Z.left ⟶ Proj 𝒜) [IsClosedImmersion e]

theorem complement_embedding (j : X ⟶ Z) (r : Z ⟶ X) (split : j ≫ r = 𝟙 X) :
    IsClosedImmersion (j.left ≫ e) := by
  have : IsSeparated (r.left ≫ X.hom) := by rw [Over.w]; infer_instance
  have : IsSeparated r.left := IsSeparated.of_comp r.left X.hom
  have : IsClosedImmersion (j.left ≫ r.left) := by
    rw [← Over.comp_left,split]
    exact inferInstanceAs (IsClosedImmersion (𝟙 X.left))
  have := IsClosedImmersion.of_comp j.left r.left
  infer_instance

include e in
theorem quotient_atlas [GrpObj Z] :
    Nonempty (Atlas Z.left (inverseMap Z) (origin (identityPoint Z))) := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.hom
  have := separated e
  obtain ⟨D,_⟩ := atlas e (inverseMap_twice Z)
    (closed_origin _ (identityPoint_over Z)) (fixed_origin _ (identityPoint_fixed Z))
    (show origin (identityPoint Z) ∈ (⊤ : Z.left.Opens) from trivial)
  exact ⟨D⟩

end
end ACSP.Inversion.ProjectivePair.Cech
