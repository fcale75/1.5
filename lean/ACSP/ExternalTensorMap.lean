import ACSP.LineTensorPairing
import ACSP.LineRatioImage

/-! # A section on one factor gives a map to the direct image on the other -/
namespace ACSP.Inversion.ProjectivePair.Cech.TensorPairing
open AlgebraicGeometry CategoryTheory LocalFrameMap Scheme.Modules
noncomputable section
variable {X Y Z : Scheme.{0}} {L : X.Modules} {N : Y.Modules} {M : Z.Modules}
    {f : X ⟶ Z} {π : X ⟶ Y}
    (T : TensorPairing ((pullback f).obj M) ((pullback π).obj N) L)
set_option maxHeartbeats 1200000

def bySection (s : Γ(M,⊤)) : (pullback π).obj N ⟶ L :=
  show SheafOfModules.Hom _ _ from ⟨{
    app := fun V => ModuleCat.ofHom (T.mul V.unop (productLocal f M V.unop s))
    naturality := by
      intro V W i
      ext x
      have a := T.natural (leOfHom i.unop) (productLocal f M V.unop s) x
      unfold productLocal LocalFrameMap.res at a
      rw [SectionProduct.restrict_twice] at a
      exact a }⟩

def multiply (s : Γ(M,⊤)) : N ⟶ (pushforward π).obj L :=
  (pullbackPushforwardAdjunction π).homEquiv N L (T.bySection s)

theorem multiply_app (s : Γ(M,⊤)) (U : Y.Opens) (x : Γ(N,U)) :
    (T.multiply s).app U x =
      T.mul _ (productLocal f M (π ⁻¹ᵁ U) s) (LocalFrameMap.pullSection π N U x) := by
  unfold multiply
  rw [Adjunction.homEquiv_unit]
  rfl

theorem multiply_frame (s : Γ(M,⊤)) {U : Y.Opens} {x : Γ(N,U)}
    (hx : LocalFrameMap.FrameOn N U x) :
    (T.atFrame (inverseImage_frame π hx)).iso.hom.app (π ⁻¹ᵁ U)
      ((toOpen _ (π ⁻¹ᵁ U)).app _ (productLocal f M _ s)) =
    (toOpen L (π ⁻¹ᵁ U)).app _ ((T.multiply s).app U x) := by
  rw [T.multiply_app]
  exact T.atFrame_apply (inverseImage_frame π hx) _

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
