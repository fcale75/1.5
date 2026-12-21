import ACSP.OpenLocalIso
import ACSP.ProductOnChart

/-! # Tensor products of invertible sheaves described on local sections -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V W : X.Opens}
set_option maxHeartbeats 1400000

/-- Pairing with a frame of N identifies M with the product bundle L. -/
structure TensorPairing (M N L : X.Modules) where
  mul : ∀ U : X.Opens, Γ(M,U) →ₗ[Γ(X,U)] Γ(N,U) →ₗ[Γ(X,U)] Γ(L,U)
  natural : ∀ {U V : X.Opens} (h : V ≤ U) (x : Γ(M,U)) (y : Γ(N,U)),
    mul V (LocalFrameMap.res M h x) (LocalFrameMap.res N h y) =
      LocalFrameMap.res L h (mul U x y)
  frame : ∀ {U : X.Opens} (y : Γ(N,U)), LocalFrameMap.FrameOn N U y →
    Function.Bijective (fun x => mul U x y)

namespace TensorPairing
variable (T : TensorPairing M N L)

def atFrame {y : Γ(N,U)} (hy : LocalFrameMap.FrameOn N U y) : LocalIso M L U where
  map V h := (T.mul V).flip (LocalFrameMap.res N h y)
  natural := by
    intro V W h b x
    change T.mul W _ _ = _
    have a := T.natural b x (LocalFrameMap.res N h y)
    unfold LocalFrameMap.res at a
    rw [SectionProduct.restrict_twice] at a
    exact a
  bij := by
    intro V h
    refine T.frame _ ?_
    intro W b
    unfold LocalFrameMap.res
    rw [SectionProduct.restrict_twice]
    exact hy W _

theorem atFrame_apply {y : Γ(N,U)} (hy : LocalFrameMap.FrameOn N U y) (x : Γ(M,U)) :
    (T.atFrame hy).iso.hom.app U ((toOpen M U).app U x) = (toOpen L U).app U (T.mul U x y) := by
  rw [LocalIso.iso_apply]
  change (toOpen L U).app U (T.mul U x (N.presheaf.map (𝟙 (Opposite.op U)) y)) = _
  rw [N.presheaf.map_id]
  rfl

end TensorPairing
end
end ACSP.Inversion.ProjectivePair.Cech
