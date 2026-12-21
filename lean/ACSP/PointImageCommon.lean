import ACSP.CechPointSquare
import ACSP.OddEvaluationSheaf

/-! # Transporting the chosen value of a line bundle at a common rational point -/
namespace ACSP.Inversion.ProjectivePair.Cech.PointImage
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {k : Type} [Field k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {x : Spec (CommRingCat.of k) ⟶ X} {y : Spec (CommRingCat.of k) ⟶ Y}
    {d : Y ⟶ X} {L : X.Modules} {M : Y.Modules} {T : (Spec (CommRingCat.of k)).Modules}
set_option maxHeartbeats 1000000

def commonFiber (a : x ≫ p = 𝟙 _) (b : y ≫ q = 𝟙 _) (T : (Spec (CommRingCat.of k)).Modules) :
    Sections p ((pushforward x).obj T) ⊤ ≃ₗ[k] Sections q ((pushforward y).obj T) ⊤ where
  toFun z := z
  invFun z := z
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r z := by
    exact congrArg (fun c : Γ(Spec (CommRingCat.of k),⊤) => c • (show Γ(T,⊤) from z))
      ((scalar_formula (U := ⊤) a r).trans (scalar_formula (U := ⊤) b r).symm)

theorem common_value (a : x ≫ p = 𝟙 _) (b : y ≫ q = 𝟙 _) (h : y ≫ d = x)
    (z : Sections p ((pushforward x).obj T) ⊤) :
    ((combineImages d h).inv.app T).app ⊤ z = commonFiber a b T z := by
  have w := (combineImages d h).inv_hom_id_app T
  have e := congrArg (fun m : (pushforward x).obj T ⟶ (pushforward x).obj T => m.app ⊤ z) w
  exact (combined_global d h T (((combineImages d h).inv.app T).app ⊤ z)).symm.trans e

theorem along_epi (rat : y ≫ q = 𝟙 _) (free : LocalFrameMap.locallyFreeOne M)
    (j : (pullback y).obj M ≅ T) : Epi (alongSection j) := by
  have e : alongSection j = LocalFrameMap.pull y M ≫ (pushforward y).map j.hom :=
    (pullbackPushforwardAdjunction y).homEquiv_unit _ _ _
  have := unit_epi rat free
  rw [e]
  infer_instance

end
end ACSP.Inversion.ProjectivePair.Cech.PointImage
