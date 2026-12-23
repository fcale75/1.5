import ACSP.EulerFrameCoordinate
namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y : Scheme.{0}} {M N L : X.Modules} {U : X.Opens}

variable {f : Y ⟶ X} {t : Y ⟶ Y} {e : Γ(M,U)}

theorem deck_one (eq : t = 𝟙 Y) (h : t ≫ f = f) (b : Γ(Y,f ⁻¹ᵁ U)) :
    deckRing h U b = b := by
  subst t
  change (𝟙 Y : Y ⟶ Y).appLE _ _ _ b = _
  have e : (𝟙 Y : Y ⟶ Y).appLE _ _ (deck_open h U) = (𝟙 Y : Y ⟶ Y).app (f ⁻¹ᵁ U) :=
    Scheme.Hom.appLE_eq_app _ (U := f ⁻¹ᵁ U)
  rw [e,Scheme.Hom.id_app]
  rfl

theorem deck_coord (h : t ≫ f = f) (fr : FrameOn M U e) (x : Γ(directImage M f,⊤)) :
    coord (pull_generator f fr) ((deckAct h M).app ⊤ x) =
      deckRing h U (coord (pull_generator f fr) x) := by
  let a := coord (pull_generator f fr) x
  have fixed : (deckAct h M).app U (pullSection f M U e) = pullSection f M U e :=
    congrArg (fun u : M ⟶ directImage M f => u.app U e) (deck_fixed h M)
  have ex : a • pullSection f M U e = LocalFrameMap.res (directImage M f) le_top x :=
    coord_eq (pull_generator f fr) _
  apply (pull_generator f fr).1
  change coord _ _ • _ = _ • _
  refine (coord_eq (pull_generator f fr) ((deckAct h M).app ⊤ x)).trans ?_
  change LocalFrameMap.res (directImage M f) le_top ((deckAct h M).app ⊤ x) =
    deckRing h U a • pullSection f M U e
  rw [← naturality]
  refine (congrArg ((deckAct h M).app U) ex.symm).trans ?_
  exact (deck_smul h U a (pullSection f M U e)).trans
    (congrArg (fun z : Γ((Scheme.Modules.pullback f).obj M,f ⁻¹ᵁ U) => deckRing h U a • z) fixed)

end
end ACSP.Polarization.Euler
