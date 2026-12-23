import ACSP.ThetaComparisonCriterion

namespace ACSP.Inversion.ProjectivePair.Cech.TensorPairing
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {M N L M' N' L' M'' N'' L'' : X.Modules}
  {U V : X.Opens}

variable (T : TensorPairing M N L)

/-- A frame of the first factor identifies the second with the product. -/
theorem frame_first (line : locallyFreeOne N) {x : Γ(M,U)}
    (hx : LocalFrameMap.FrameOn M U x) : Function.Bijective (T.mul U x) := by
  choose W hw e he using line
  have cov : LineAtlas.Covers W := fun z => ⟨z, hw z⟩
  have b := LineAtlas.bijective (M := N) (L := L) (U := U) cov
    (fun V h y => T.mul V (LocalFrameMap.res M h x) y)
    (by
      intro V h Z j y
      rw [← T.natural,LineAtlas.restrict_twice])
    (by
      intro i V h a
      let s := LocalFrameMap.res M h x
      let t := LocalFrameMap.res N a (e i)
      have hs : LocalFrameMap.FrameOn M V s := PointFrames.frame_restrict hx h
      have ht : LocalFrameMap.FrameOn N V t := PointFrames.frame_restrict (he i) a
      have g := PointFrames.product_frame T hs ht V le_rfl
      rw [LineAtlas.restrict_id] at g
      change Function.Bijective (T.mul V s)
      apply ((he i V a).of_comp_iff (T.mul V s)).mp
      have eq : (T.mul V s) ∘ (fun c : Γ(X,V) => c • t) =
          (fun c : Γ(X,V) => c • T.mul V s t) := by
        funext c
        exact map_smul _ _ _
      change Function.Bijective ((T.mul V s) ∘ (fun c : Γ(X,V) => c • t))
      rw [eq]
      exact g)
  rw [LineAtlas.restrict_id] at b
  exact b

def exchange (line : locallyFreeOne N) : TensorPairing N M L where
  mul U := (T.mul U).flip
  natural h _ _ := T.natural h _ _
  frame _ h := T.frame_first line h

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
