import ACSP.SectionToSheaf
import Mathlib.Topology.Sheaves.Functors

/-! # Direct image preserves injectives for additive sheaves

The opens containing the image of a fixed open are closed under
finite intersections. This gives exactness of inverse image.
-/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
noncomputable section
set_option maxHeartbeats 1800000
variable {X Y Z : TopCat.{0}}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X} {G : TopCat.Sheaf AddCommGrpCat.{0} Y}
    {H : TopCat.Sheaf AddCommGrpCat.{0} Z}
    (f : Y ⟶ X) (g : Z ⟶ Y)

open TopologicalSpace

theorem opens_flat : RepresentablyFlat (Opens.map f) where
  cofiltered U := {
    nonempty := ⟨StructuredArrow.mk (Y := ⊤) (homOfLE (show U ≤ (Opens.map f).obj ⊤ by
      rw [Opens.map_top]; exact le_top))⟩
    cone_objs V W := by
      have e : U ≤ (Opens.map f).obj (V.right ⊓ W.right) :=
        le_inf (leOfHom V.hom) (leOfHom W.hom)
      refine ⟨StructuredArrow.mk (Y := V.right ⊓ W.right) (homOfLE e),
        StructuredArrow.homMk (homOfLE inf_le_left) ?_,
        StructuredArrow.homMk (homOfLE inf_le_right) ?_,trivial⟩ <;> apply Subsingleton.elim
    cone_maps V W a b := ⟨V,𝟙 _,by ext; apply Subsingleton.elim⟩ }

abbrev push := TopCat.Sheaf.pushforward AddCommGrpCat.{0} f

attribute [local instance] reflectsLimits_of_reflectsIsomorphisms in
theorem push_injective : (push f).PreservesInjectiveObjects := by
  have := opens_flat f
  have : PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{0} f) := by
    unfold TopCat.Sheaf.pullback
    apply CategoryTheory.Functor.sheafPullbackConstruction.preservesFiniteLimits
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} f)

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
