import ACSP.CechBundleArrows

/-! # The canonical maps between pullbacks of a single bundle

For g followed by f, the transition from f*L to (fg)*L is the
unique map over g whose composite with the unit for f is the unit
for fg. This description makes the transitivity check independent
of choices of isomorphisms between iterated inverse images. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {f g h j r s : X ⟶ X} {L M N P : X.Modules}

set_option maxHeartbeats 800000

open LocalFrameMap

def transitionIso (L : X.Modules) (e : g ≫ f = h) :
    (pullback g).obj ((pullback f).obj L) ≅ (pullback h).obj L :=
  ((conjugateIsoEquiv
    ((pullbackPushforwardAdjunction f).comp (pullbackPushforwardAdjunction g))
    (pullbackPushforwardAdjunction h)).symm (combineImages f e)).symm.app L

def bundleTransition (L : X.Modules) (e : g ≫ f = h) :
    (pullback f).obj L ⟶ (pushforward g).obj ((pullback h).obj L) :=
  alongSection (transitionIso L e)

theorem transition_unit (L : X.Modules) (e : g ≫ f = h) :
    overComp e (pull f L) (bundleTransition L e) = pull h L := by
  let i := transitionIso L e
  have unit : (pull f L ≫ (pushforward f).map (pull g ((pullback f).obj L))) ≫
      (combineImages f e).hom.app ((pullback g).obj ((pullback f).obj L)) =
      pull h L ≫ (pushforward h).map i.inv := by
    have w := unit_conjugateEquiv_symm
      ((pullbackPushforwardAdjunction f).comp (pullbackPushforwardAdjunction g))
      (pullbackPushforwardAdjunction h) (combineImages f e).hom L
    rw [Adjunction.comp_unit_app] at w
    exact w
  have nat : (pushforward f).map ((pushforward g).map i.hom) ≫
      (combineImages f e).hom.app _ = (combineImages f e).hom.app _ ≫
        (pushforward h).map i.hom := (combineImages f e).hom.naturality i.hom
  unfold overComp bundleTransition alongSection
  rw [Adjunction.homEquiv_unit]
  change pull f L ≫ (pushforward f).map (pull g _ ≫ (pushforward g).map i.hom) ≫ _ = _
  rw [Functor.map_comp,Category.assoc,nat,← Category.assoc,← Category.assoc,unit,
    Category.assoc,← Functor.map_comp,i.inv_hom_id,(pushforward h).map_id,Category.comp_id]

theorem overComp_injective (L : X.Modules) (e : g ≫ f = h) (N : X.Modules) :
    Function.Injective (fun a : (pullback f).obj L ⟶ (pushforward g).obj N =>
      overComp e (pull f L) a) := by
  intro a b eq
  apply ((pullbackPushforwardAdjunction f).homEquiv L _).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  apply (cancel_mono ((combineImages f e).hom.app N)).mp
  rw [Category.assoc,Category.assoc]
  exact eq

theorem transition_identity (L : X.Modules) (f : X ⟶ X) :
    bundleTransition L (Category.id_comp f) = (pushforwardId X).inv.app _ := by
  apply overComp_injective L (Category.id_comp f)
  exact (transition_unit L _).trans (overComp_id _).symm

theorem transition_composite (L : X.Modules) (e : g ≫ f = h) (d : j ≫ g = r)
    (u : j ≫ h = s) (v : r ≫ f = s) :
    overComp d (bundleTransition L e) (bundleTransition L u) = bundleTransition L v := by
  apply overComp_injective L v
  change overComp v (pull f L) _ = overComp v (pull f L) _
  rw [← overComp_assoc e d u v,transition_unit,transition_unit,transition_unit]

end
end ACSP.Inversion.ProjectivePair.Cech

