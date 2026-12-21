import ACSP.LineFrameIsoClass

/-! # The product of two local frames is a local frame -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointFrames
variable (B : PointFrames p r L)
variable (A : PointFrames p r M) (D : PointFrames p r N) (T : TensorPairing M N L)

theorem product_frame {s : Γ(M,U)} {t : Γ(N,U)} (hs : LocalFrameMap.FrameOn M U s)
    (ht : LocalFrameMap.FrameOn N U t) :
    LocalFrameMap.FrameOn L U (T.mul U s t) := by
  intro V j
  rw [← T.natural]
  let v := LocalFrameMap.res N j t
  have bij := (T.frame v (frame_restrict ht j)).comp (hs V j)
  have eq : (fun c : Γ(X,V) => c • T.mul V (LocalFrameMap.res M j s) v) =
      (fun u => T.mul V u v) ∘ (fun c : Γ(X,V) => c • LocalFrameMap.res M j s) := by
    funext c
    simp only [Function.comp_apply,map_smul,LinearMap.smul_apply]
  exact (congrArg Function.Bijective eq).mpr bij

def productBasis (x : P) : PointFrame L (origin (r x)) where
  dom := (A.frame x).dom ⊓ (D.frame x).dom
  mem := ⟨(A.frame x).mem,(D.frame x).mem⟩
  t := T.mul _ (LocalFrameMap.res M inf_le_left (A.frame x).t)
    (LocalFrameMap.res N inf_le_right (D.frame x).t)
  frame := product_frame T (frame_restrict (A.frame x).frame inf_le_left)
    (frame_restrict (D.frame x).frame inf_le_right)

def tensorScalar (x : P) : kˣ :=
  let t := productBasis A D T x
  Units.mk0 (B.ev x t.mem t.t) ((B.ev_ne x t.mem _).mpr ⟨_,le_rfl,t.mem,t.frame⟩)

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
