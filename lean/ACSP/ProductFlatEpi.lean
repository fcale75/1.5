import ACSP.OddMultiplicationCover

/-! # Products with a flat surjection and cancellation of group laws -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory MonObj
noncomputable section
variable {S : Scheme.{0}} {Y X : Over S} (f : Y ⟶ X)
set_option maxHeartbeats 1000000

theorem right_square (Z : Over S) :
    IsPullback (fst Y Z).left (f ▷ Z).left f.left (fst X Z).left := by
  have eq : (f ▷ Z).left ≫ (snd X Z).left = (snd Y Z).left :=
    congrArg Over.Hom.left (whiskerRight_snd f Z)
  refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback X.hom Z.hom)
  · change IsPullback _ ((f ▷ Z).left ≫ (snd X Z).left) (f.left ≫ X.hom) Z.hom
    rw [eq,Over.w]
    exact IsPullback.of_hasPullback _ _
  · exact congrArg Over.Hom.left (whiskerRight_fst f Z).symm

theorem left_square (Z : Over S) :
    IsPullback (snd Z Y).left (Z ◁ f).left f.left (snd Z X).left := by
  have eq : (Z ◁ f).left ≫ (fst Z X).left = (fst Z Y).left :=
    congrArg Over.Hom.left (whiskerLeft_fst Z f)
  refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback Z.hom X.hom).flip
  · change IsPullback _ ((Z ◁ f).left ≫ (fst Z X).left) (f.left ≫ X.hom) Z.hom
    rw [eq,Over.w]
    exact (IsPullback.of_hasPullback _ _).flip
  · exact congrArg Over.Hom.left (whiskerLeft_snd Z f).symm

theorem flat_epi_square [Flat f.left] [Surjective f.left] : Epi (f ⊗ₘ f) := by
  have base {A B : Over S} (g : A ⟶ B) {u : A.left ⟶ Y.left} {v : B.left ⟶ X.left}
      (sq : IsPullback u g.left f.left v) : Epi g := by
    have : Flat g.left := MorphismProperty.of_isPullback (P := @Flat) sq inferInstance
    have : Surjective g.left :=
      MorphismProperty.of_isPullback (P := @Surjective) sq inferInstance
    have := Flat.epi_of_flat_of_surjective g.left
    constructor
    intro W a b h
    ext1
    exact (cancel_epi g.left).mp (congrArg Over.Hom.left h)
  rw [tensorHom_def]
  have := base (f ▷ Y) (right_square f Y)
  have := base (X ◁ f) (left_square f X)
  infer_instance

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
