import ACSP.AffineOrbitQuotient

/-! # Inverse images of invariant opens under an orbit map -/
namespace ACSP.FreeAction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech.LocalFrameMap
noncomputable section
variable {G : Type} [Group G] {U V Y X Z : Scheme.{0}}
set_option maxHeartbeats 1500000

theorem orbit_points {p : Y ⟶ X} [Etale p] (T : Translations p G)
    (x y : Y) (e : p x = p y) : ∃ g, T.d g x = y := by
  obtain ⟨z,hx,hy⟩ := Scheme.Pullback.exists_preimage_pullback x y e
  obtain ⟨g,t,rfl⟩ := T.cover z
  rw [← Scheme.Hom.comp_apply,T.first] at hx
  change t = x at hx
  rw [← Scheme.Hom.comp_apply,T.second] at hy
  subst x
  exact ⟨g,hy⟩

theorem saturation {p : Y ⟶ X} [Etale p] (T : Translations p G)
    (i : U ⟶ Y) (d : G → (U ⟶ U)) (comm : ∀ g, d g ≫ i = i ≫ T.d g) :
    p ⁻¹' Set.range (i ≫ p) = Set.range i := by
  ext y
  constructor
  · rintro ⟨x,eq⟩
    obtain ⟨g,rfl⟩ := orbit_points T (i x) y eq
    exact ⟨d g x,congrArg (fun u : U ⟶ Y => u x) (comm g)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,rfl⟩

theorem image_open {p : Y ⟶ X} [Etale p] [Surjective p] [IsFinite p]
    (T : Translations p G) (i : U ⟶ Y) [IsOpenImmersion i]
    (d : G → (U ⟶ U)) (comm : ∀ g, d g ≫ i = i ≫ T.d g) :
    IsOpen (Set.range (i ≫ p)) := by
  rw [← (Flat.isQuotientMap_of_surjective p).isOpen_preimage,saturation T i d comm]
  exact i.isOpenEmbedding.isOpen_range

end
end ACSP.FreeAction
