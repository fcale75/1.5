import ACSP.FlatFrameEqualizer

namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
set_option maxHeartbeats 2200000
variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {p q : Z ⟶ Y} {g : Z ⟶ X}
  {M N : X.Modules} {U : X.Opens}


def viaMap (h : p ≫ f = g) (M : X.Modules) : directImage M f ⟶ directImage M g :=
  (pushforward f).map (alongSection (compositePull M h)) ≫ (combineImages f h).hom.app _

theorem viaMap_pull (h : p ≫ f = g) (M : X.Modules) :
    pull f M ≫ viaMap h M = pull g M := by
  have eq : compositeIso h (Iso.refl ((pullback f).obj M)) (compositePull M h) =
      Iso.refl _ := by
    ext1
    simp [compositeIso]
  have w := composite_along h (Iso.refl ((pullback f).obj M)) (compositePull M h)
  rw [eq,along_refl,along_refl] at w
  exact w

theorem viaMap_open (h : p ≫ f = g) (U : X.Opens) : g ⁻¹ᵁ U ≤ p ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  change g ⁻¹ᵁ U ≤ (p ≫ f) ⁻¹ᵁ U
  rw [h]

theorem viaMap_smul (h : p ≫ f = g) (a : Γ(Y,f ⁻¹ᵁ U))
    (x : Γ((pullback f).obj M,f ⁻¹ᵁ U)) :
    (viaMap h M).app U (a • x) = p.appLE _ _ (viaMap_open h U) a •
      (show Γ((pullback g).obj M,g ⁻¹ᵁ U) from (viaMap h M).app U x) := by
  let N := (pullback g).obj M
  let i := homOfLE (viaMap_open h U)
  let j := alongSection (compositePull M h)
  change N.presheaf.map i.op (j.app (f ⁻¹ᵁ U) (a • x)) =
    Z.presheaf.map i.op (p.app (f ⁻¹ᵁ U) a) •
      N.presheaf.map i.op (j.app (f ⁻¹ᵁ U) x)
  rw [Hom.app_smul]
  exact N.map_smul i (p.app (f ⁻¹ᵁ U) a) _

theorem viaMap_on_frame (h : p ≫ f = g) (e : Γ(M,U)) (c : Γ(Y,f ⁻¹ᵁ U)) :
    (viaMap h M).app U (c • pullSection f M U e) =
    p.appLE _ _ (viaMap_open h U) c • pullSection g M U e := by
  have fix : (viaMap h M).app U (pullSection f M U e) = pullSection g M U e :=
    congrArg (fun j : M ⟶ directImage M g => j.app U e) (viaMap_pull h M)
  rw [viaMap_smul,fix]

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
