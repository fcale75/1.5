import DoubleQuotient
import ACSP.ThetaResolution
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Automorphisms of the base lifting to the cover preserve the quotient line -/
namespace ACSP.Polarization.DoubleCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2600000
variable {X Y Z : Scheme.{0}}

theorem unit_iso (a : X ⟶ X) [IsIso a] : IsIso (unitMap a) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ConcreteCategory.bijective_of_isIso (a.app U)

theorem unit_comp (a : Z ⟶ Y) (b : Y ⟶ X) :
    unitMap b ≫ (pushforward b).map (unitMap a) ≫
      (pushforwardComp a b).hom.app (functions Z) = unitMap (a ≫ b) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  rfl

theorem unit_congr {f g : Y ⟶ X} (e : f = g) :
    unitMap f ≫ (pushforwardCongr e).hom.app (functions Y) = unitMap g := by
  subst g
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change ((pushforwardCongr (rfl : f = f)).hom.app (functions Y)).app U ((unitMap f).app U x) = _
  rw [pushforwardCongr_hom_app_app]
  change (functions Y).presheaf.map (𝟙 _) _ = _
  erw [(functions Y).presheaf.map_id]
  rfl

def lifted (f : Y ⟶ X) (a : X ⟶ X) (b : Y ⟶ Y)
    [IsIso a] [IsIso b] (w : b ≫ f = f ≫ a) :
    quotient f ≅ (pushforward a).obj (quotient f) := by
  have := unit_iso a
  have := unit_iso b
  have : (pushforward a).IsEquivalence := translation_equivalence a
  let r : direct f ≅ (pushforward a).obj (direct f) :=
    (pushforward f).mapIso (asIso (unitMap b)) ≪≫ (pushforwardComp b f).app (functions Y) ≪≫
      (pushforwardCongr w).app (functions Y) ≪≫ ((pushforwardComp f a).app (functions Y)).symm
  refine cokernel.mapIso (unitMap f) ((pushforward a).map (unitMap f))
    (asIso (unitMap a)) r ?_ ≪≫ (PreservesCokernel.iso (pushforward a) (unitMap f)).symm
  let j := (pushforwardComp f a).app (functions Y)
  change unitMap f ≫ (pushforward f).map (unitMap b) ≫
    (pushforwardComp b f).hom.app (functions Y) ≫
    (pushforwardCongr w).hom.app (functions Y) ≫ j.inv =
    unitMap a ≫ (pushforward a).map (unitMap f)
  rw [← cancel_mono j.hom]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  change _ = unitMap a ≫ (pushforward a).map (unitMap f) ≫
    (pushforwardComp f a).hom.app (functions Y)
  rw [unit_comp f a,← Category.assoc _ _ ((pushforwardCongr w).hom.app (functions Y)),
    ← Category.assoc _ _ ((pushforwardCongr w).hom.app (functions Y)),unit_comp,unit_congr]

def quotient_pull (f : Y ⟶ X) (a : X ⟶ X) (b : Y ⟶ Y)
    [IsIso a] [IsIso b] (w : b ≫ f = f ≫ a) :
    (Scheme.Modules.pullback a).obj (quotient f) ≅ quotient f := by
  have : (pushforward a).IsEquivalence := translation_equivalence a
  exact (Scheme.Modules.pullback a).mapIso (lifted f a b w) ≪≫
    asIso ((pullbackPushforwardAdjunction a).counit.app (quotient f))

end
end ACSP.Polarization.DoubleCover
#print axioms ACSP.Polarization.DoubleCover.quotient_pull
