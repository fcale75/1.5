import ACSP.LinePointEquiv

/-! # Reducedness and properness descend along a retraction -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem reduced_retract {X Z : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    (j : Z ⟶ X) (b : X ⟶ Z) (h : j ≫ b = 𝟙 Z) : AlgebraicGeometry.IsReduced Z := by
  constructor
  intro U
  apply isReduced_of_injective (b.app U).hom
  have inj (f : Z ⟶ Z) (e : f = 𝟙 Z) : Function.Injective (f.app U).hom := by
    subst f
    rw [Scheme.Hom.id_app]
    exact fun _ _ eq => eq
  intro a c eq
  apply inj (j ≫ b) h
  exact congrArg (j.app (b ⁻¹ᵁ U)).hom eq

theorem proper_retract {S : Scheme.{0}} {X Z : Over S} [IsProper X.hom]
    (j : Z ⟶ X) (b : X ⟶ Z) (h : j ≫ b = 𝟙 Z) : IsProper Z.hom := by
  have : IsSeparated (b.left ≫ Z.hom) := by rw [Over.w]; infer_instance
  have : IsSeparated b.left := IsSeparated.of_comp b.left Z.hom
  have : IsClosedImmersion (j.left ≫ b.left) := by
    change IsClosedImmersion (j ≫ b).left
    rw [h]
    change IsClosedImmersion (𝟙 Z.left)
    infer_instance
  have : IsClosedImmersion j.left := IsClosedImmersion.of_comp j.left b.left
  rw [← Over.w j]
  infer_instance

end
end ACSP.Inversion.ProjectivePair.Cech
