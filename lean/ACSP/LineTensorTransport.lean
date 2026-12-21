import ACSP.LineTensorPairing
import ACSP.LineBundleSections

/-! # Transport a tensor product pairing along three isomorphisms of line bundles -/
namespace ACSP.Inversion.ProjectivePair.Cech.TensorPairing
open AlgebraicGeometry CategoryTheory LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L M' N' L' : X.Modules}
set_option maxHeartbeats 1200000

def onSections (a : M' ≅ M) (U : X.Opens) : Γ(M',U) →ₗ[Γ(X,U)] Γ(M,U) where
  toFun := a.hom.app U
  map_add' := map_add _
  map_smul' := a.hom.app_smul

def transport (T : TensorPairing M N L) (a : M' ≅ M) (b : N' ≅ N) (c : L ≅ L') :
    TensorPairing M' N' L' where
  mul U := LinearMap.mk₂ Γ(X,U)
    (fun x y => onSections c U (T.mul U (onSections a U x) (onSections b U y)))
    (by intros; simp only [map_add,LinearMap.add_apply])
    (by intros; simp only [map_smul,LinearMap.smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul])
  natural := by
    intro U V h x y
    change c.hom.app V (T.mul V (a.hom.app V (LocalFrameMap.res M' h x)) (b.hom.app V (LocalFrameMap.res N' h y))) =
      LocalFrameMap.res L' h (c.hom.app U (T.mul U (a.hom.app U x) (b.hom.app U y)))
    rw [naturality,naturality,T.natural,naturality]
  frame := by
    intro U y hy
    exact (ConcreteCategory.bijective_of_isIso (c.hom.app U)).comp
      ((T.frame _ (frame_iso b hy)).comp (ConcreteCategory.bijective_of_isIso (a.hom.app U)))

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
