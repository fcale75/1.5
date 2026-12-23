import ACSP.OrbitMapDescent

/-! # Products of étale surjections and integrality of the target -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj LocalFrameMap
noncomputable section
variable {k : Type} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)
set_option maxHeartbeats 1800000

namespace OrbitMap

theorem tensor_cover {V W : Over S} (f : Y ⟶ X) (g : V ⟶ W)
    [Etale f.left] [Surjective f.left] [Etale g.left] [Surjective g.left] :
    Etale (f ⊗ₘ g).left ∧ Surjective (f ⊗ₘ g).left := by
  have : Etale (f ▷ V).left :=
    MorphismProperty.of_isPullback (P := @Etale) (right_square f V) inferInstance
  have : Surjective (f ▷ V).left :=
    MorphismProperty.of_isPullback (P := @Surjective) (right_square f V) inferInstance
  have : Etale (X ◁ g).left :=
    MorphismProperty.of_isPullback (P := @Etale) (left_square g X) inferInstance
  have : Surjective (X ◁ g).left :=
    MorphismProperty.of_isPullback (P := @Surjective) (left_square g X) inferInstance
  rw [tensorHom_def,Over.comp_left]
  exact ⟨inferInstance,inferInstance⟩

theorem epi (f : Y ⟶ X) [Etale f.left] [Surjective f.left] : Epi f := by
  have := Flat.epi_of_flat_of_surjective f.left
  constructor
  intro W a b h
  ext1
  exact (cancel_epi f.left).mp (congrArg Over.Hom.left h)

theorem triple_epi (f : Y ⟶ X) [Etale f.left] [Surjective f.left] :
    Epi ((f ⊗ₘ f) ⊗ₘ f) := by
  obtain ⟨e,s⟩ := tensor_cover f f
  obtain ⟨e',s'⟩ := tensor_cover (f ⊗ₘ f) f
  exact epi _

theorem proper_tensor (Y X : Over S) [IsProper Y.hom] [IsProper X.hom] :
    IsProper (Y ⊗ X).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

theorem proper (f : Y ⟶ X) [Surjective f.left] [IsProper Y.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom] : IsProper X.hom := by
  have : UniversallyClosed (f.left ≫ X.hom) := by rw [Over.w]; infer_instance
  have := UniversallyClosed.of_comp_surjective f.left X.hom
  constructor

set_option backward.isDefEq.respectTransparency.types false in
theorem integral (f : Y ⟶ X) [Flat f.left] [Surjective f.left]
    [AlgebraicGeometry.IsIntegral Y.left] : AlgebraicGeometry.IsIntegral X.left := by
  have : IrreducibleSpace X.left := f.left.surjective.irreducibleSpace f.left.continuous
  have reduced (x : X.left) : _root_.IsReduced (X.left.presheaf.stalk x) := by
    obtain ⟨y,rfl⟩ := f.left.surjective x
    apply isReduced_of_injective (f.left.stalkMap y).hom
    algebraize [(f.left.stalkMap y).hom]
    have : Module.FaithfullyFlat (X.left.presheaf.stalk (f.left y))
        (Y.left.presheaf.stalk y) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap f.left y) (f.left.toLRSHom.prop y)
    exact ‹RingHom.FaithfullyFlat _›.injective
  have := isReduced_of_isReduced_stalk X.left
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end OrbitMap

end
end ACSP.Inversion.ProjectivePair.Cech
