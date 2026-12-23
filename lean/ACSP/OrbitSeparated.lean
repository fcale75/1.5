import ACSP.OrbitCoverProducts
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! # Separatedness descends along a proper surjection

The double fibre product maps properly onto the diagonal. Indeed its
map to the square of the source is proper, and so is the map of squares.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj LocalFrameMap
noncomputable section
variable {k : Type} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)
set_option maxHeartbeats 1800000

namespace OrbitMap
open CategoryTheory.Limits

theorem proper_square (f : Y ⟶ X) [IsProper f.left] : IsProper (f ⊗ₘ f).left := by
  have : IsProper (f ▷ Y).left :=
    MorphismProperty.of_isPullback (P := @IsProper) (right_square f Y) inferInstance
  have : IsProper (X ◁ f).left :=
    MorphismProperty.of_isPullback (P := @IsProper) (left_square f X) inferInstance
  rw [tensorHom_def,Over.comp_left]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
theorem separated (f : Y ⟶ X) [IsProper Y.hom] [IsProper f.left] [Surjective f.left] :
    IsSeparated X.hom := by
  let p := pullback.fst f.left f.left
  let q := pullback.snd f.left f.left
  have h : p ≫ f.left = q ≫ f.left := pullback.condition
  have base : p ≫ Y.hom = q ≫ Y.hom := by
    rw [← Over.w f,← Category.assoc,h,Category.assoc]
  let j := pullback.lift p q base
  have : IsProper j := by
    have : IsProper (j ≫ pullback.fst Y.hom Y.hom) := by
      rw [show j ≫ pullback.fst Y.hom Y.hom = p from pullback.lift_fst _ _ _]
      infer_instance
    exact IsProper.of_comp _ (pullback.fst Y.hom Y.hom)
  have eq : (p ≫ f.left) ≫ pullback.diagonal X.hom = j ≫ (f ⊗ₘ f).left := by
    apply pullback.hom_ext
    · have e : (f ⊗ₘ f).left ≫ pullback.fst X.hom X.hom = pullback.fst Y.hom Y.hom ≫ f.left :=
        congrArg Over.Hom.left (tensorHom_fst f f)
      rw [Category.assoc,pullback.diagonal_fst,Category.comp_id,Category.assoc,e,
        ← Category.assoc,pullback.lift_fst]
    · have e : (f ⊗ₘ f).left ≫ pullback.snd X.hom X.hom = pullback.snd Y.hom Y.hom ≫ f.left :=
        congrArg Over.Hom.left (tensorHom_snd f f)
      rw [Category.assoc,pullback.diagonal_snd,Category.comp_id,Category.assoc,e,
        ← Category.assoc,pullback.lift_snd,h]
  have := proper_square f
  have : UniversallyClosed ((p ≫ f.left) ≫ pullback.diagonal X.hom) := by
    rw [eq]
    infer_instance
  have := UniversallyClosed.of_comp_surjective (p ≫ f.left) (pullback.diagonal X.hom)
  exact ⟨IsClosedImmersion.of_isPreimmersion _ (pullback.diagonal X.hom).isClosedMap.isClosed_range⟩

end OrbitMap

end
end ACSP.Inversion.ProjectivePair.Cech
