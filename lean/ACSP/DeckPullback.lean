import ACSP.LineBundleSections

/-!
# Deck transformations on the direct image of a pulled-back module

For t over X, adjunction gives the map to the direct image by t
from the unit for f. Its effect on sections is semilinear over the
ordinary pullback of functions by t.
-/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
open Scheme.Modules
noncomputable section
variable {X Y : Scheme.{0}} {f : Y ⟶ X} {t u : Y ⟶ Y} {M : X.Modules}

variable (h : t ≫ f = f)

def deckIso (h : t ≫ f = f) (N : Y.Modules) :
    (pushforward f).obj ((pushforward t).obj N) ≅ (pushforward f).obj N :=
  (pushforwardComp t f).app N ≪≫ (pushforwardCongr h).app N

def deckLift (h : t ≫ f = f) (M : X.Modules) :
    (pullback f).obj M ⟶ (pushforward t).obj ((pullback f).obj M) :=
  ((pullbackPushforwardAdjunction f).homEquiv M _).symm
    (pull f M ≫ (deckIso h _).inv)

def deckAct (h : t ≫ f = f) (M : X.Modules) : directImage M f ⟶ directImage M f :=
  (pushforward f).map (deckLift h M) ≫ (deckIso h _).hom

theorem deck_fixed (M : X.Modules) : pull f M ≫ deckAct h M = pull f M := by
  have a := ((pullbackPushforwardAdjunction f).homEquiv M
    ((pushforward t).obj ((pullback f).obj M))).apply_symm_apply
    (pull f M ≫ (deckIso h _).inv)
  rw [Adjunction.homEquiv_unit] at a
  change pull f M ≫ (pushforward f).map (deckLift h M) = _ at a
  unfold deckAct
  rw [← Category.assoc,a,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem deck_open (h : t ≫ f = f) (U : X.Opens) : f ⁻¹ᵁ U ≤ t ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  change f ⁻¹ᵁ U ≤ (t ≫ f) ⁻¹ᵁ U
  rw [h]

def deckRing (h : t ≫ f = f) (U : X.Opens) :
    Γ(Y,f ⁻¹ᵁ U) →+* Γ(Y,f ⁻¹ᵁ U) :=
  (t.appLE _ _ (deck_open h U)).hom

theorem deck_smul (U : X.Opens) (a : Γ(Y,f ⁻¹ᵁ U))
    (x : Γ((pullback f).obj M,f ⁻¹ᵁ U)) :
    (deckAct h M).app U (a • x) = deckRing h U a •
      (show Γ((pullback f).obj M,f ⁻¹ᵁ U) from (deckAct h M).app U x) := by
  let N := (pullback f).obj M
  let i := homOfLE (deck_open h U)
  change N.presheaf.map i.op ((deckLift h M).app (f ⁻¹ᵁ U) (a • x)) =
    Y.presheaf.map i.op (t.app (f ⁻¹ᵁ U) a) •
      N.presheaf.map i.op ((deckLift h M).app (f ⁻¹ᵁ U) x)
  rw [Hom.app_smul]
  exact N.map_smul i (t.app (f ⁻¹ᵁ U) a) _

theorem deckRing_comp (k : u ≫ f = f) (U : X.Opens) (a : Γ(Y,f ⁻¹ᵁ U)) :
    deckRing h U (deckRing k U a) =
      deckRing (t := t ≫ u) (by rw [Category.assoc,k,h]) U a := by
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.Hom.appLE_comp_appLE t u _ _ _ (deck_open k U) (deck_open h U))) a

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
