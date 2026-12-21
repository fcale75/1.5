import ACSP.ProperPointMaps

/-! # An arrow which is a retract of an étale morphism is étale

Base change the larger map to the smaller target. The smaller source is
a section of an unramified map on this base change.
-/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem etale_retract {A B X Y : Scheme.{0}} (f : A ⟶ B) (g : X ⟶ Y) [Etale g]
    (i : A ⟶ X) (r : X ⟶ A) (j : B ⟶ Y) (p : Y ⟶ B)
    (hi : i ≫ r = 𝟙 A) (hj : j ≫ p = 𝟙 B)
    (forward : i ≫ g = f ≫ j) (backward : r ≫ f = g ≫ p) : Etale f := by
  let u := pullback.lift i f forward
  let v := pullback.fst g j ≫ r
  have split : u ≫ v = 𝟙 A := by
    unfold u v
    rw [← Category.assoc,pullback.lift_fst,hi]
  have eq : v ≫ f = pullback.snd g j := by
    unfold v
    rw [Category.assoc,backward,← Category.assoc,pullback.condition,Category.assoc,hj,
      Category.comp_id]
  have : Etale (v ≫ f) := by rw [eq]; infer_instance
  have := FormallyUnramified.of_comp v f
  have := locallyOfFiniteType_of_comp v f
  have : Etale (u ≫ v) := by rw [split]; infer_instance
  have := Etale.of_comp u v
  have h : u ≫ pullback.snd g j = f := pullback.lift_snd _ _ _
  rw [← h]
  infer_instance

end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
