import ACSP.LinePointLinear
import ACSP.LineClosedDetection

/-! # On a reduced Jacobson scheme, values in frames at closed points determine sections -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

structure PointFrames (p : X ⟶ Spec (CommRingCat.of k))
    (r : P → (Spec (CommRingCat.of k) ⟶ X)) (L : X.Modules) where
  rat : ∀ x, r x ≫ p = 𝟙 _
  frame : ∀ x, PointFrame L (origin (r x))
  cover : ∀ z : X, IsClosed ({z} : Set X) → ∃ x, origin (r x) = z
  free : locallyFreeOne L

namespace PointFrames
variable (B : PointFrames p r L)

def ev (x : P) (h : origin (r x) ∈ U) : Sections p L U →ₗ[k] k :=
  (B.frame x).eval (B.rat x) h

theorem ev_res (x : P) (j : V ≤ U) (h : origin (r x) ∈ V) (s : Sections p L U) :
    B.ev x h (restrict p L j s) = B.ev x (j h) s :=
  (B.frame x).eval_res (B.rat x) j h s

theorem ev_mul (x : P) (h : origin (r x) ∈ U) (a : Γ(X,U)) (s : Sections p L U) :
    B.ev x h (a • s) = value (r x) h a * B.ev x h s :=
  (B.frame x).read_mul h a s

theorem ev_ne (x : P) (h : origin (r x) ∈ U) (s : Sections p L U) :
    B.ev x h s ≠ 0 ↔ GeneratesNear L (origin (r x)) s :=
  (B.frame x).eval_nonzero (B.rat x) h s

theorem eq_of_ev [AlgebraicGeometry.IsReduced X] [JacobsonSpace X] (s t : Sections p L U)
    (h : ∀ x (hx : origin (r x) ∈ U), B.ev x hx s = B.ev x hx t) : s = t := by
  apply sub_eq_zero.mp
  apply closed_detection B.free
  intro z hz cl
  obtain ⟨x,rfl⟩ := B.cover z cl
  intro gen
  apply (B.ev_ne x hz (s-t)).mpr gen
  rw [map_sub,h x hz,sub_self]

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
